namespace Mesh.S2.Band

abbrev Graph := Nat → Nat → Prop

def covers (E : Graph) (n r : Nat) :=
  ∀ x y, x < y → y < n → y ≤ x+r → E x y

/-- f maps new ranks back to old ones. For a prefix of length d strictly
between two survivors, at most b-a-1 members survive. Charge all others
except possibly the observer itself. E uses increasing endpoint order. -/
structure Wave (E : Graph) (n m k : Nat) where
  f : Nat → Nat
  bound : ∀ a, a < m → f a < n
  mono : ∀ a b, a < b → b < m → f a < f b
  charge : ∀ a b d v, a < b → b < m → f a + d < f b → v < n →
    (∀ z, f a < z → z ≤ f a+d → z ≠ v → E (min v z) (max v z)) →
    d ≤ b-a-1 + k + (if f a < v ∧ v ≤ f a+d then 1 else 0)

variable {E F : Graph} {n m l k r : Nat}

theorem liftNear (w : Wave E n m k) (band : covers E n r)
    (x y : Nat) (xy : x < y) (hy : y < m) (near : y+k ≤ x+r) :
    w.f y ≤ w.f x+r := by
  apply Classical.byContradiction
  intro h
  have c := w.charge x y r (w.f x) xy hy (by omega) (w.bound x (by omega)) (by
    intro z lo hi _
    rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
    have := w.bound y hy
    exact band _ _ lo (by omega) hi)
  split at c <;> omega

/-- A common sender in the previous round survived delivery. It need not
survive the subsequent calls. Both recipients receive the other's ID. -/
def dial (w : Wave E n m k) (r x y : Nat) :=
  ∃ v, x < v ∧ v < y ∧ w.f v ≤ w.f x+r ∧ w.f y ≤ w.f v+r ∧
    E (w.f x) (w.f v) ∧ E (w.f v) (w.f y)

/-- Guaranteed subgraph after bilateral closing: retain short old links
or mutually call from delivered lists. Other calls may only add edges. -/
def step (w : Wave E n m k) (q : Wave F m l k) (r : Nat) : Graph := fun a b =>
  (q.f b ≤ q.f a+r ∧ F (q.f a) (q.f b)) ∨ dial w r (q.f a) (q.f b)

theorem preserve (w : Wave E n m k) (q : Wave F m l k)
    (wide : 3*k+1 ≤ r) (old : covers E n r) (now : covers F m r) :
    covers (step w q r) l r := by
  intro a b ab hb near
  have xy := q.mono a b ab hb
  have hy := q.bound b hb
  by_cases short : q.f b ≤ q.f a+r
  · exact Or.inl ⟨short, now _ _ xy hy short⟩
  let v := q.f a + (r-k)
  have span : q.f b ≤ q.f a + 2*(r-k) := by
    apply Classical.byContradiction
    intro h
    have c := q.charge a b (2*(r-k)) v ab hb (by omega) (by unfold v; omega) (by
      intro z lo hi ne
      unfold v at *
      apply now <;> omega)
    split at c <;> omega
  have xv : q.f a < v := by unfold v; omega
  have vy : v < q.f b := by unfold v; omega
  have left := liftNear w old _ _ xv (by omega) (by unfold v; omega)
  have right := liftNear w old _ _ vy hy (by unfold v; omega)
  exact Or.inr ⟨v, xv, vy, left, right,
    old _ _ (w.mono _ _ xv (by omega)) (w.bound v (by omega)) left,
    old _ _ (w.mono _ _ vy hy) (w.bound _ hy) right⟩

end Mesh.S2.Band
