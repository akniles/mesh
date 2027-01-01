import MeshProtocol.OldPair

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h d r e : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

/-- Parent: blindDistance. A step is either an old class with both
representatives surviving, or a not necessarily bonded physical bridge. -/
def Span (E : Execution (proto Id q) Δ) (T r e : Nat) (x y : Id) :=
  (E.Bonded T r x y ∧ Stays E r e x ∧ Stays E r e y) ∨
  ∀ t, r ≤ t → t ≤ e → E.linked t x y

theorem spanMaturity (ok : Ready env H b) {s : Nat} (due : s+T < H)
    (start : s+Δ ≤ r) (stop : e ≤ s+T) {x y : Id}
    (hit : (env.run b).contact s x y ∨ ∃ p ≤ s, (env.run b).linked p x y)
    (av : ∀ t, s ≤ t → t ≤ s+T → (env.run b).allowed t x y) :
    Span (env.run b) T r e x y ∧ Span (env.run b) T r e y x := by
  have edge (t) (l : r ≤ t) (g : t ≤ e) : (env.run b).linked t x y := by
    have z := ok.matures (T := t-s) (by omega) s (by omega) x y hit
      (fun i a g' => av i a (by omega))
    rwa [show s+(t-s) = t by omega] at z
  exact ⟨.inr edge,.inr fun t l g => reverseLink _ (edge t l g)⟩

private theorem youngEq {x y : Id} (pair : (env.run b).Bonded T r x y) (early : r < T) : x = y := by
  induction pair with
  | self => rfl
  | contact | back => omega
  | keep _ _ _ ih => exact ih (by omega)
  | symm _ ih => exact (ih early).symm
  | trans _ _ i j => exact (i early).trans (j early)

/-- Each Span costs at most one oldPair budget, including before T.
No bound on the number of devices inside a step. -/
theorem blindDistance (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (pos : 0 < Δ) (delay : Δ+Δ ≤ T)
    (size : 400*(h+k) < n₀) (lt : d < H) (win : d ≤ r+T)
    (cap : ∀ t, T ≤ t → t < d → ∀ v, AtMost h (BlindRow (env.run b) T t v))
    (prior : ∀ t ≤ d, ∀ u v, (env.run b).Bonded T t u v → Path (Aged (env.run b) T t) u v)
    {x y : Id} (bad : BlindRow (env.run b) T d x y) (ne : x ≠ y)
    {n : Nat} (route : Nat → Id) (src : route 0 = x) (dst : route n = y)
    (steps : ∀ i < n, Span (env.run b) T r e (route i) (route (i+1)))
    (last : e+Δ+Δ ≤ d) : e < r+n*(400*(h+k)*Δ+400*Δ) := by
  let E := env.run b
  let L := 400*(h+k)*Δ+400*Δ
  by_contra! fit
  change r+n*L ≤ e at fit
  have go (i) (le : i ≤ n) : Layer env b x (r+i*L) (route i) := by
    induction i with
    | zero => exact .inl src.symm
    | succ i ih =>
      have m := ih (by omega)
      have g := Nat.mul_le_mul_right L le
      rw [Nat.succ_mul] at g ⊢
      have dl : Δ ≤ L := by unfold L; omega
      have endAt : r+(i*L+L) ≤ e := by omega
      rcases steps i le with ⟨bond,sx,sy⟩|edge
      · by_cases age : T ≤ r
        · have carry (t) (l : r ≤ t) (z : t ≤ e) : E.Bonded T t (route i) (route (i+1)) := by
            induction t, l using Nat.le_induction with
            | base => exact bond
            | succ t a ih => exact (ih (by omega)).keep (sx _ (by omega) z) (sy _ (by omega) z)
          refine oldPair ok adm pctOk positive delay (r := r+i*L) (by omega) size ?_ (by omega)
            (by omega) (fun t a z => cap t (by omega) (by omega))
            (fun t z => prior t (by omega)) (carry _ (by omega) (by omega))
            (fun t a z => sx t (by omega) (by omega)) (fun t a z => sy t (by omega) (by omega)) m
          dsimp [L]; omega
        rw [← youngEq bond (by omega)]
        exact m.imp_right fun z => retainID env z (by omega)
      rcases m with eq|mem
      · rw [eq]; exact .inr (stored E (reverseLink E (edge _ (by omega) endAt))).2
      exact .inr (retainID env (relayID env mem (fun t a z => edge t (by omega) (by omega))) (by omega))
  have got := go n le_rfl
  rw [dst] at got
  exact bad.2.2.1 (retainID env (got.resolve_left ne) (by omega))

end Mesh.Replay
