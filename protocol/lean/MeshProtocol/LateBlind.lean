import MeshProtocol.EarlyBlind

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

/-- Parent: bound the remote side of a recent merger. The same list works
at all eligible base ticks; no counting of different tapes or different rows. -/
theorem lateBlind (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pos : 0 < Δ) (time : Δ+n₀*Δ+Δ+Δ ≤ T) (pctOk : pct ≤ 100) (positive : 0 < pct)
    (size : 400*(h+k) < n₀) (fail : ¬ (env.run b).KeepsBonds T H) :
    let E := env.run b
    ∃ d x, ∃ L : List Id, 2*T < d ∧ d+1 < H ∧ L.Nodup ∧ h < L.length ∧
      (∀ t ≤ d, ∀ u v, E.Bonded T t u v → Path (Aged E T t) u v) ∧
      (∀ t, T ≤ t → t < d → ∀ u, AtMost h (BlindRow E T t u)) ∧
      ∀ y ∈ L, BlindRow E T d x y ∧ Stays E (d-T) d x ∧ Stays E (d-T) d y ∧
        ∀ r, d-T ≤ r → r+400*(h+k)*Δ+400*Δ+Δ+Δ ≤ d → ¬ E.Bonded T r x y := by
  let E := env.run b
  have mul := Nat.mul_le_mul_right n₀ positive
  rw [Nat.one_mul] at mul
  obtain ⟨d,x,age,lt,bad,prior,cap,_⟩ := firstBlind (h := h) ok adm pos (by omega) pctOk (by omega) fail
  unfold AtMost at bad
  push Not at bad
  obtain ⟨L,nd,all,len⟩ := bad
  have distinct (y) (m : y ∈ L) := (E.allowed_online ((all y m).2.1 d (by omega) le_rfl)).2
  have late : 2*T < d := by
    by_contra! early
    obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil L (show L ≠ [] by intro z; subst L; simp at len)
    exact (all y m).2.2.1 ((earlyLearn ok adm early (by omega) age time (all y m).1).resolve_left (distinct y m))
  refine ⟨d,x,L,late,lt,nd,len,prior,cap,?_⟩
  intro y m
  have av := (all y m).2.1
  have sx : Stays E (d-T) d x := fun t l z => (E.allowed_online (av t l z)).1
  have sy : Stays E (d-T) d y := fun t l z => (E.allowed_online (E.allowed_symm (av t l z))).1
  refine ⟨all y m,sx,sy,?_⟩
  intro r l g p
  have got := oldPair (d := d-Δ-Δ) (j := x) ok adm pctOk positive (by omega) (by omega) size
    (by omega) (by omega) (by omega) (fun t a b => cap t (by omega) (by omega))
    (fun t a => prior t (by omega)) p (fun t a b => sx t (by omega) (by omega))
    (fun t a b => sy t (by omega) (by omega)) (.inl rfl)
  exact (all y m).2.2.1 (got.resolve_left (distinct y m))

end Mesh.Replay
