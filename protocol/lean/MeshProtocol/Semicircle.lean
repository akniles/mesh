import MeshProtocol.Flood

namespace Mesh.Semicircle

/-- Positions in the complete pre-departure archive, not survivor ranks. -/
def dist (n x y : Nat) := if x ≤ y then y-x else n+y-x

def call (n x y : Nat) := x ≠ y ∧ dist n x y ≤ n/2

/-- Accept the nearest incoming call. Only surviving callers appear. -/
def take (n : Nat) (live : Nat → Prop) (x y : Nat) :=
  live x ∧ live y ∧ call n x y ∧
  ∀ z, live z → call n z y → dist n x y ≤ dist n z y

variable {n x y : Nat} {live : Nat → Prop} {E : Nat → Nat → Prop}

private theorem join {a b c : Nat} (p : Path E a b) (q : Path E b c) : Path E a c := by
  induction q with
  | here => exact p
  | step _ e ih => exact .step ih e

/-- A rejected short arc splits at a closer surviving caller. -/
theorem arc {x y : Nat} (bounds : ∀ i, live i → i < n)
    (install : ∀ i j, take n live i j → E i j)
    (hx : live x) (hy : live y) (c : call n x y) : Path E x y := by
  by_cases a : take n live x y
  · exact .step .here (install x y a)
  have bad : ¬∀ z, live z → call n z y → dist n x y ≤ dist n z y :=
    fun h => a ⟨hx,hy,c,h⟩
  simp only [Classical.not_forall, Nat.not_le] at bad
  obtain ⟨z,hz,d,lt⟩ := bad
  have bx := bounds x hx
  have by' := bounds y hy
  have bz := bounds z hz
  have split : call n x z ∧ dist n x z < dist n x y := by
    unfold call at *
    unfold dist at *
    by_cases h : x ≤ y <;> by_cases i : z ≤ y <;> by_cases j : x ≤ z <;>
      simp only [h,i,j, ↓reduceIte] at c d lt ⊢ <;> omega
  exact join (arc bounds install hx hz split.1) (arc bounds install hz hy d)
termination_by dist n x y
decreasing_by all_goals omega

theorem connected (bounds : ∀ i, live i → i < n)
    (install : ∀ i j, take n live i j → E i j ∧ E j i)
    (hx : live x) (hy : live y) : Path E x y := by
  by_cases eq : x = y
  · subst y; exact .here
  by_cases c : call n x y
  · exact arc bounds (fun i j a => (install i j a).1) hx hy c
  have d : call n y x := by
    have := bounds x hx
    have := bounds y hy
    unfold call dist at *
    split at c <;> split <;> omega
  have rev := arc (E := fun i j => E j i) bounds (fun i j a => (install i j a).2) hy hx d
  clear hx eq c d
  induction rev with
  | here => exact .here
  | step _ e ih => exact join (.step .here e) ih

/-- At most one accepted outgoing and one accepted incoming call per survivor. -/
theorem unique (bounds : ∀ i, live i → i < n) {z : Nat} (a : take n live x y) :
    (take n live x z → y = z) ∧ (take n live z y → x = z) := by
  have bx := bounds x a.1
  have by' := bounds y a.2.1
  constructor
  · intro b
    have bz := bounds z b.2.1
    have p := a.2.2.1
    have q := b.2.2.1
    have r := a.2.2.2 z b.2.1
    have s := b.2.2.2 y a.2.1
    unfold call dist at p q r s
    by_cases h : x ≤ y <;> by_cases i : x ≤ z <;> by_cases j : y ≤ z <;>
      by_cases k : z ≤ y <;> simp only [h,i,j,k, ↓reduceIte] at p q r s <;> omega
  · intro b
    have bz := bounds z b.1
    have r := a.2.2.2 z b.1 b.2.2.1
    have s := b.2.2.2 x a.1 a.2.2.1
    unfold dist at r s
    by_cases h : x ≤ y <;> by_cases i : z ≤ y <;>
      simp only [h,i, ↓reduceIte] at r s <;> omega

end Mesh.Semicircle
