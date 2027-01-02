import Std

namespace MeshProtocol.Shortcut

/-- Minimum ID of a half-open walk in the unrolled seed cycle. -/
def Least (id : Nat → Nat) (i d a : Nat) : Prop :=
  (∃ t < d, id (i+t) = a) ∧ ∀ t < d, a ≤ id (i+t)

/-- Potential tags. Delivery loss or expiration can only delete derivations. -/
inductive Tag (id : Nat → Nat) : Nat → Nat → Nat → Prop where
  | seed (i) : Tag id i 1 (id i)
  | join {i d a b} : Tag id i d a → Tag id (i+d) d b → a ≠ b →
      Tag id i (d+d) (min a b)

variable {id : Nat → Nat} {n i d a : Nat}

theorem Tag.least (h : Tag id i d a) : Least id i d a := by
  induction h with
  | seed i =>
    refine ⟨⟨0, by decide, rfl⟩, fun t ht => ?_⟩
    have : t = 0 := by omega
    simp [this]
  | @join i d a b _ _ _ l r =>
    constructor
    · obtain ⟨x, hx, ex⟩ := l.1
      obtain ⟨y, hy, ey⟩ := r.1
      by_cases h : a ≤ b
      · exact ⟨x, by omega, by omega⟩
      · exact ⟨d+y, by omega, by rw [← Nat.add_assoc, ey]; omega⟩
    · intro t ht
      by_cases h : t < d
      · have := l.2 t h; omega
      · have e := r.2 (t-d) (by omega)
        rw [show i+d+(t-d) = i+t by omega] at e
        omega

private theorem full {b j : Nat} (p : 0 < n)
    (period : ∀ x y, x % n = y % n → id x = id y)
    (hd : n ≤ d) (l : Least id i d a) (r : Least id j d b) : a ≤ b := by
  obtain ⟨t, _, e⟩ := r.1
  let u := ((j+t)%n + n - i%n)%n
  have hi := Nat.mod_lt i p
  have h := l.2 u (Nat.lt_of_lt_of_le (Nat.mod_lt _ p) hd)
  rw [← e, ← period (i+u) (j+t) (by
    unfold u
    rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
      show i%n + ((j+t)%n + n - i%n) = (j+t)%n + n by omega,
      Nat.add_mod_right, Nat.mod_mod])]
  exact h

theorem Tag.cutoff (p : 0 < n)
    (period : ∀ x y, x % n = y % n → id x = id y)
    (h : Tag id i d a) : d < 2*n := by
  cases h with
  | seed => omega
  | join l r ne =>
    apply Nat.lt_of_not_ge
    intro big
    exact ne (Nat.le_antisymm (full p period (by omega) l.least r.least)
      (full p period (by omega) r.least l.least))

/-- No useful doubling below one lap is lost to the equality test. -/
theorem safeJoin {b : Nat}
    (unique : ∀ x y, x < y → y < x+n → id x ≠ id y)
    (short : d+d ≤ n) (l : Tag id i d a) (r : Tag id (i+d) d b) :
    Tag id i (d+d) (min a b) := by
  apply Tag.join l r
  obtain ⟨x, hx, ex⟩ := l.least.1
  obtain ⟨y, hy, ey⟩ := r.least.1
  rw [← ex, ← ey]
  exact unique _ _ (by omega) (by omega)

/-- The extra constant absorbs a final incomplete block of the old cycle. -/
theorem currentBound {j live k : Nat}
    (shrink : 2^j * n ≤ 3^j * (live + 15*k))
    (p : 0 < n) (period : ∀ x y, x % n = y % n → id x = id y)
    (h : Tag id i (2^j) a) : 4^j < 3^j * (2*(live + 15*k)) := by
  have t := Nat.mul_lt_mul_of_pos_left (h.cutoff p period) (Nat.pow_pos (by decide : 0 < 2) (n := j))
  rw [← Nat.mul_pow, show 2*2 = 4 by decide, Nat.mul_left_comm (2^j) 2 n] at t
  rw [Nat.mul_left_comm (3^j) 2]
  omega

end MeshProtocol.Shortcut
