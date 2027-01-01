import MeshProtocol.Dynamics

namespace Mesh.Execution
variable {Id Msg Mem : Type} {P : Protocol Id Msg Mem} {Δ : Nat} (E : Execution P Δ)

/-- First bond ticks keep the original deadline. Every subsequent full window
of uninterrupted obligation must contain an actual path, even during churn. -/
def BoundedRecovery (T R H : Nat) : Prop :=
  (∀ t u v, t < H → E.Bonded T t u v →
    (t = 0 ∨ ¬ E.Bonded T (t-1) u v) → Path (E.linked t) u v) ∧
  (∀ t u v, t + R < H → (∀ s, t ≤ s → s ≤ t + R → E.Bonded T s u v) →
    ∃ s, t ≤ s ∧ s ≤ t + R ∧ Path (E.linked s) u v)

theorem boundedOfKeeps {T R H : Nat} (h : E.KeepsBonds T H) : E.BoundedRecovery T R H := by
  refine ⟨fun t u v ht hb _ => h t u v ht hb, ?_⟩
  intro t u v ht hb
  exact ⟨t, Nat.le_refl t, Nat.le_add_right t R, h t u v (by omega) (hb t (Nat.le_refl t) (Nat.le_add_right t R))⟩

theorem boundedZero {T H : Nat} : E.BoundedRecovery T 0 H ↔ E.KeepsBonds T H := by
  refine ⟨?_, fun h => E.boundedOfKeeps h⟩
  intro h t u v ht hb
  obtain ⟨s, lo, hi, hp⟩ := h.2 t u v ht (by
    intro s lo hi
    have : s = t := by omega
    exact this.symm ▸ hb)
  have : s = t := by omega
  subst s
  exact hp

end Mesh.Execution
