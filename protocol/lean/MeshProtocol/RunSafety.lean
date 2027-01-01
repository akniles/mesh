import MeshProtocol.DoubleContact
import MeshProtocol.BondFacts

namespace Mesh.Algorithm
variable {Id : Type} [DecidableEq Id] [Fintype Id] {p : Params} {Δ : Nat}
  (E : Execution (protocol (Id := Id) p) Δ)

/-- The state after this tick and all emitted actions use only known identifiers,
including during offline intervals and on return. -/
theorem runSafe (t : Nat) (v : Id) :
    Safe (E.Knows t v) v (E.memory (t+1) v, E.actions t v) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have startGood : Good (E.Knows t v) v (E.memory t v) := by
      cases t with
      | zero =>
        rw [E.start]
        change Good _ _ (Mem.start v (E.capable v))
        constructor
        · rfl
        all_goals
          intro u hu
          obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hu
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ho
          simp [Mem.start] at he
      | succ t =>
        have old := (ih t (by omega)).good
        refine ⟨old.me_eq, fun u hu => .remembers (old.slots u hu) ?_,
          fun u hu => .remembers (old.links u hu) ?_⟩
        · exact List.mem_append.mpr (.inl hu)
        · exact List.mem_append.mpr (.inr hu)
    by_cases on : E.online t v
    · rw [E.runs on]
      apply step_safe (.self t v) _ startGood
      intro e he u hu
      cases e with
      | woke => simp [eventIds] at hu
      | contact x => simp [eventIds] at hu; subst u; exact .contact he
      | linked x => simp [eventIds] at hu; subst u; exact .linked he
      | received x m => exact .message he hu
    · rw [(E.sleeps on).1, (E.sleeps on).2]
      exact ⟨startGood, by simp⟩

theorem noGuessing : E.NoGuessing := by
  intro t v
  have h := (runSafe E t v).acts
  exact ⟨fun u a => h _ a u (by simp [actionIds]),
    fun u m a w hw => h _ a w (List.mem_cons_of_mem _ hw)⟩

theorem dialIndex {s : Nat} {u v : Id} (on : E.online s u) (c : E.contact s u v) :
    ∃ i : Nat, (E.actions s u)[i]? = some (.link v) := by
  apply List.mem_iff_getElem?.mp
  have eq := congrArg Prod.snd (E.runs on)
  dsimp only at eq
  rw [eq]
  exact dialEveryContact p _ _ _ _ ((E.told_contact s u v).2 ⟨on,c⟩)

theorem contactDeadline {s T : Nat} {u v : Id} (stable : E.StableContacts T)
    (c : E.contact s u v) (delay : Δ ≤ T)
    (admit : ∀ t, s ≤ t → t ≤ s + Δ → (E.memory t v).accepts u)
    (keep : ∀ t, s ≤ t → t < s + T →
      .unlink v ∉ E.actions t u ∧ .unlink u ∉ E.actions t v) :
    E.linked (s + T) u v := by
  obtain ⟨i, hi⟩ := dialIndex E (E.allowed_online (stable s u v c s le_rfl (by omega))).1 c
  exact stable.linkByDeadline c delay hi admit keep

end Mesh.Algorithm
