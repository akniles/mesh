import MeshProtocol.Cone
import MeshProtocol.Model

namespace Mesh.Execution
variable {Id Msg Mem : Type} [Fintype Id] {P : Protocol Id Msg Mem} {Δ : Nat}
  (E : Execution P Δ)

/-- Coordinates may collapse a whole training reservoir to one point. -/
theorem coneRadius (p : Id → Nat) {s d : Nat}
    (locality : ∀ t ≤ d, ∀ x y, E.contact t x y →
      p x ≤ p y + (if t < s then 0 else 1) ∧ p y ≤ p x + (if t < s then 0 else 1))
    {t : Nat} (td : t ≤ d) {x y : Id} (h : y ∈ E.cone t x) :
    p x ≤ p y + (if t < s then 0 else 2^(t-s)) := by
  classical
  induction t generalizing x y with
  | zero => simp [cone] at h; subst y; omega
  | succ t ih =>
    rw [cone,List.mem_append,List.mem_flatMap] at h
    rcases h with c | ⟨z,l,r⟩
    · have a : E.Near (t+1) x (.contact y) := of_decide_eq_true (List.mem_filter.mp c).2
      have b := Or.elim a (fun h => (locality _ td _ _ h).1) (fun h => (locality _ td _ _ h).2)
      have : 0 < 2^(t+1-s) := Nat.pow_pos (by decide)
      split_ifs at * <;> omega
    have a := ih (by omega) l
    have b := ih (by omega) r
    by_cases ts : t < s
    · rw [ite_eq_left ts] at a b; omega
    rw [ite_eq_right ts] at a b
    rw [ite_eq_right (by omega : ¬ t+1 < s),show t+1-s = t-s+1 by omega,Nat.pow_succ]
    omega

/-- At d, even paths leaving the bond class cannot cross the coordinate cut
if all physically available crossings lie outside the causal radius. -/
theorem remoteCut (safe : E.NoGuessing) (p : Id → Nat) {s d H T c : Nat}
    (locality : ∀ t ≤ d, ∀ x y, E.contact t x y →
      p x ≤ p y + (if t < s then 0 else 1) ∧ p y ≤ p x + (if t < s then 0 else 1))
    (remote : ∀ x y, p x ≤ c → c < p y → E.allowed d x y → p x + 2^(d-s) < p y)
    (time : d < H) {u v : Id} (b : E.Bonded T d u v) (l : p u ≤ c) (r : c < p v) :
    ¬ E.KeepsBonds T H := by
  intro keeps
  have closed : ∀ x y, Path (E.linked d) x y → p x ≤ c → p y ≤ c := by
    intro x y path
    induction path with
    | here => exact id
    | @next z y _ e ih =>
      intro hx
      by_contra bad
      have a : E.allowed d z y := by
        cases d with
        | zero => exact (E.no_links _ _ e).elim
        | succ d => exact ((E.link_next _ _ _).mp e).1
      have far := remote _ _ (ih hx) (by omega) a
      have near := E.coneRadius p locality le_rfl (E.coneSym ((E.coneSafety safe d).1 _ _ e))
      split at near <;> omega
  exact Nat.not_lt_of_le (closed _ _ (keeps d u v time b) l) r

end Mesh.Execution

namespace Mesh.Environment
open Execution
variable {Id Msg Mem : Type} {P : Protocol Id Msg Mem} {Δ : Nat}
  (env : Environment P Δ) {k T n₀ a f pct : Nat} {W : Nat → Nat}

/-- A single short partial chain, even at a null outcome, protects that
edge in every run. Only the small class and bond need coexist. -/
theorem protectedAcrossBits (adm : env.Admissible k T n₀ a f pct W)
    {t : Nat} {x y : Id} (ne : x ≠ y)
    (w : ∃ ω, (env.run ω).Bonded T t x y ∧
      ∃ n < n₀, AtMost n ((env.run ω).network T t y)) :
    ∀ ω, (env.run ω).allowed (t+1) x y := by
  obtain ⟨b,h,small⟩ := w
  intro ω
  exact (env.allowed_is_fixed b ω _ _ _).mp ((adm b).2.2.2.2.1 t x y h ne small)

/-- In a remote cut construction, even a single outcome with a crossing
bond must have a remote pair in its class (whole-class density test). -/
theorem remoteMember (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < pct)
    (p : Id → Nat) {d c R : Nat} {ω : Randomness Id}
    (remote : ∀ x y, p x ≤ c → c < p y → (env.run ω).allowed d x y → p x + R < p y)
    (b : Randomness Id) (u : Id) (A B : List Id) (na : A.Nodup) (nb : B.Nodup)
    (dis : ∀ x ∈ A, x ∉ B)
    (cover : ∀ x, (env.run b).network T d u x ↔ x ∈ A ∨ x ∈ B)
    (l : ∀ x ∈ A, p x ≤ c) (r : ∀ x ∈ B, c < p x)
    (area : 0 < A.length * B.length) :
    ∃ x ∈ A, ∃ y ∈ B, p x + R < p y := by
  by_contra no
  have bound := (adm b).2.2.2.1 d u A B na nb dis cover (A ×ˢ B) (na.product nb) (by
    intro z hz
    change z ∈ A.flatMap (fun x => B.map (Prod.mk x)) at hz
    obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    exact ⟨hx,hy,fun h => no ⟨x,hx,y,hy,remote x y (l x hx) (r y hy)
      ((env.allowed_is_fixed b ω _ _ _).mp (h d (Nat.sub_le _ _) le_rfl))⟩⟩)
  have len : ∀ L : List Id, (L ×ˢ B).length = L.length * B.length := by
    intro L
    induction L with
    | nil => exact (Nat.zero_mul _).symm
    | cons x xs ih =>
      change (B.map (Prod.mk x) ++ (xs ×ˢ B)).length = _
      simp [ih,Nat.succ_mul,Nat.add_comm]
  rw [len] at bound
  have lt := Nat.mul_lt_mul_of_pos_right (show 100-pct < 100 by omega) area
  rw [Nat.mul_comm 100] at lt
  exact (Nat.not_lt_of_le bound) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 100)).mpr lt)

end Mesh.Environment
