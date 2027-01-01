import MeshProtocol.S2

namespace Mesh.Friends
open S2
variable {Id : Type} (w : World Id) (F : Nat → Id → Id → Prop)
  (G : Id → Id → Prop)

/-- F c u v reports an external introduction with known ID, not an edge.
Symmetric notifications suffice; the proof even tolerates one-sided calls. -/
def Target (E : Nat → Id → Id → Prop) (R : Nat) : Prop :=
  ∀ c u v, u ≠ v → F c u v → ∀ s ≥ c, w.live (s+R) u → w.live (s+R) v →
    ∃ i, s ≤ i ∧ i ≤ s+R ∧ Path (E i) u v

def dial (t : Nat) (u v : Id) := w.live t u ∧ u ≠ v ∧ F t u v

/-- Accept all, never close. No calls from stored or inferred pairs. -/
def edges : Nat → Id → Id → Prop
  | 0 => G
  | t+1 => fun u v => w.live (t+1) u ∧ w.live (t+1) v ∧
      (edges t u v ∨ dial w F t u v ∨ dial w F t v u)

theorem installed {c t : Nat} {u v : Id} (ne : u ≠ v) (f : F c u v)
    (lt : c < t) (hu : w.live t u) (hv : w.live t v) : edges w F G t u v := by
  induction t with
  | zero => omega
  | succ t ih =>
    refine ⟨hu, hv, ?_⟩
    by_cases h : c = t
    · subst t; exact Or.inr (Or.inl ⟨w.earlier (by omega) hu, ne, f⟩)
    · exact Or.inl (ih (by omega) (w.earlier (by omega) hu) (w.earlier (by omega) hv))

theorem direct : Target w F (edges w F G) 1 := by
  intro c u v ne f s hs hu hv
  exact ⟨s+1, by omega, Nat.le_refl _, .step .here (installed w F G ne f (by omega) hu hv)⟩

namespace Bridge
private def world : World (Fin 3) where
  live i u := u ≠ 1 ∨ i < 2
  earlier := by intro i j u h l; exact l.imp_right fun hj => Nat.lt_of_le_of_lt h hj
  channel _ _ _ := False
private def meet (i : Nat) (u v : Fin 3) := i = 0 ∧ u ≠ v ∧ (u = 1 ∨ v = 1)
private def E := edges world meet (fun _ _ => False)

theorem regression (W : Nat) : world.Budget E W 1 ∧ Target world meet E 1 ∧
    Path (E 1) 0 2 ∧ ¬ Path (E 2) 0 2 ∧ ¬ Target world meet E 0 := by
  refine ⟨?_, direct world meet _, ?_, ?_, ?_⟩
  · intro v b
    refine ⟨[1], by decide, ?_⟩
    intro i _ _ z _ _ _ gone
    have h : z = 1 := Classical.byContradiction fun ne => gone (Or.inl ne)
    simp [h]
  · exact .step (v := 1) (.step .here (by simp [E, edges, world, dial, meet])) (by simp [E, edges, world, dial, meet])
  · have none : ∀ z, ¬ E 2 0 z := by
      intro z
      simp [E, edges, world, dial, meet] <;> omega
    have only : ∀ z, Path (E 2) 0 z → z = 0 := by
      intro z p
      induction p with
      | here => rfl
      | step _ e ih => subst_vars; exact (none _ e).elim
    exact fun p => absurd (only _ p) (by decide)
  · intro h
    obtain ⟨i, _, hi, p⟩ := h 0 0 1 (by decide) (by simp [meet]) 0 (Nat.le_refl _) (by simp [world]) (by simp [world])
    have : i = 0 := by omega
    subst i
    cases p with
    | step _ e => exact e
end Bridge
end Mesh.Friends
