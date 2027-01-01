import MeshProtocol.BlindBridge

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T d r e : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id}

/-- Parent: frontGap. Project a separated bond back to e. All subsequent
maturities are already represented by actual continuous links on [r,e]. -/
theorem frontProject (ok : Ready env H b) (lt : d < H) (win : d+Δ ≤ r+T)
    (P : Id → Prop) (closed : ∀ u v, Span (env.run b) T r e u v → P u → P v)
    {x y : Id} (pair : (env.run b).Bonded T d x y) (le : e ≤ d)
    (inX : P x) (outY : ¬ P y) :
    ∃ u v, (env.run b).Bonded T e u v ∧ P u ∧ ¬ P v := by
  by_contra no
  have atE {u v} (h : (env.run b).Bonded T e u v) : P u ↔ P v :=
    ⟨fun a => by_contra fun z => no ⟨u,v,h,a,z⟩,
     fun a => by_contra fun z => no ⟨v,u,h.symm,a,z⟩⟩
  suffices P x ↔ P y from outY (this.mp inX)
  clear inX outY
  induction pair with
  | self => exact Iff.rfl
  | contact c av =>
    obtain ⟨a,b⟩ := spanMaturity ok lt (r := r) (by omega) le (.inl c) av
    exact ⟨closed _ _ a,closed _ _ b⟩
  | back old l _ _ av =>
    obtain ⟨a,b⟩ := spanMaturity ok lt (r := r) (by omega) le (.inr ⟨_,l.le,old⟩) av
    exact ⟨closed _ _ a,closed _ _ b⟩
  | @keep t u v h a b ih =>
    by_cases g : e ≤ t
    · exact ih (by omega) (by omega) g
    have eq : t+1 = e := by omega
    exact atE (eq ▸ h.keep a b)
  | symm _ ih => exact (ih lt win le).symm
  | trans _ _ i j => exact (i lt win le).trans (j lt win le)

/-- Every closed cut still separating the endpoints needs a split e-class.
Either it merged strictly after r, or a representative was interrupted. -/
theorem frontGap (ok : Ready env H b) (lt : d < H) (win : d+Δ ≤ r+T)
    (P : Id → Prop) (closed : ∀ u v, Span (env.run b) T r e u v → P u → P v)
    {x y : Id} (pair : (env.run b).Bonded T d x y) (le : e ≤ d)
    (inX : P x) (outY : ¬ P y) :
    let E := env.run b
    ∃ u v, E.Bonded T e u v ∧ P u ∧ ¬ P v ∧
      (¬ E.Bonded T r u v ∨ ∃ t, r ≤ t ∧ t ≤ e ∧ (¬ E.online t u ∨ ¬ E.online t v)) := by
  obtain ⟨u,v,h,a,z⟩ := frontProject ok lt win P closed pair le inX outY
  refine ⟨u,v,h,a,z,?_⟩
  by_contra! n
  exact z (closed u v (.inl ⟨n.1,fun t l g => (n.2 t l g).1,fun t l g => (n.2 t l g).2⟩) a)

end Mesh.Replay
