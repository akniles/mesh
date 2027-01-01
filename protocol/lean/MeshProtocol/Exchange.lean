import MeshProtocol.RunSafety

namespace Mesh.Algorithm
variable {Id : Type} [DecidableEq Id] {p : Params}

/-- Lift a local response through arbitrary preceding and following events. -/
theorem response (m : Mem Id p) (es : List (Event Id (Msg Id p))) (bits : Nat → Bool)
    (e : Event Id (Msg Id p)) (he : e ∈ es) :
    ∃ n : Mem Id p, ∀ a ∈ (onEvent n e).2, a ∈ (step p m es bits).2 := by
  suffices ∃ n : Mem Id p, ∀ a ∈ (onEvent n e).2,
      a ∈ (runAll (fun x z => onEvent z x) es m).2 by
    obtain ⟨n,h⟩ := this
    refine ⟨n, fun a ha => ?_⟩
    simp only [step, Out.then, List.mem_append]
    exact .inl (.inl (.inl (.inl (h a ha))))
  induction es generalizing m with
  | nil => simp at he
  | cons x xs ih =>
    rw [runAll]
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨m,fun _ ha => List.mem_append.mpr (.inl ha)⟩
    obtain ⟨n,hn⟩ := ih (onEvent m x).1 h
    exact ⟨n,fun a ha => List.mem_append.mpr (.inr (hn a ha))⟩

theorem askOrClose (m : Mem Id p) (es : List (Event Id (Msg Id p))) (bits : Nat → Bool)
    {u : Id} (he : .linked u ∈ es) :
    .send u .askList ∈ (step p m es bits).2 ∨ .unlink u ∈ (step p m es bits).2 := by
  obtain ⟨n,h⟩ := response m es bits _ he
  simp only [onEvent,onLinked] at h
  split at h
  · exact .inl (h _ (by simp))
  split at h
  · exact .inl (h _ (by simp))
  split at h
  · exact .inl (h _ (by simp))
  · exact .inr (h _ (by simp))

variable [Fintype Id] {Δ : Nat} (E : Execution (protocol (Id := Id) p) Δ)

theorem deliver {s : Nat} {u v : Id} {msg : Msg Id p}
    (sent : .send v msg ∈ E.actions s u)
    (live : ∀ t, s ≤ t → t ≤ s+Δ → E.linked t u v) :
    ∃ t j : Nat, s < t ∧ t ≤ s+Δ ∧ (E.events t v)[j]? = some (.received u msg) := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp sent
  obtain ⟨t,j,a,b,c⟩ := E.sent_received hi live
  have on := (E.allowed_online (E.allowed_symm ((E.link_next (t-1) u v).mp
    (by rw [Nat.sub_add_cancel (by omega)]; exact live t (by omega) b)).1)).1
  rw [Nat.sub_add_cancel (by omega)] at on
  exact ⟨t,j,a,b,(E.received_sent _ _ _ _ _).mpr ⟨s,i,a,b,live s le_rfl (by omega),on,hi,c⟩⟩

theorem newRequest {s : Nat} {u v : Id} (pos : 0 < Δ) (old : ¬ E.linked s v u)
    (live : ∀ t, s+1 ≤ t → t ≤ s+1+Δ → E.linked t u v) :
    ∃ t j : Nat, s+1 < t ∧ t ≤ s+1+Δ ∧ (E.events t v)[j]? = some (.received u .askList) := by
  have first := (E.link_next s u v).mp (live _ le_rfl (by omega))
  have rev : E.linked (s+1) v u := by
    apply (E.link_next _ _ _).mpr
    refine ⟨E.allowed_symm first.1,?_,first.2.2.2,first.2.2.1⟩
    rcases first.2.1 with prior | op
    · clear first live old
      induction s with
      | zero => exact (E.no_links _ _ prior).elim
      | succ s ih =>
        obtain ⟨a,b,c,d⟩ := (E.link_next _ _ _).mp prior
        exact .inl ((E.link_next _ _ _).mpr ⟨E.allowed_symm a,
          b.elim ih (fun o => .inr (E.opened_symm o)),d,c⟩)
    exact .inr (E.opened_symm op)
  have eq := congrArg Prod.snd (E.runs (E.allowed_online first.1).1)
  dsimp only [protocol] at eq
  apply deliver E _ live
  rw [eq]
  apply (askOrClose _ _ _ ((E.told_linked s u v).mpr ⟨rev,old⟩)).resolve_right
  rw [← eq]
  exact ((E.link_next (s+1) u v).mp (live _ (by omega) (by omega))).2.2.1

end Mesh.Algorithm
