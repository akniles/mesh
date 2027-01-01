import MeshProtocol.Flood
import MeshProtocol.Band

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

private theorem prefixCase {xs : List Nat} {m : Nat} {R : Nat → Nat → Prop}
    (sorted : xs.Pairwise R) (h : x ∈ xs) :
    x ∈ xs.take m ∨ (xs.take m).length = m ∧ ∀ z ∈ xs.take m, R z x := by
  induction xs generalizing m with
  | nil => simp at h
  | cons a xs ih =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.take_succ_cons, List.mem_cons] at h ⊢
      rcases h with eq | h
      · exact .inl (.inl eq)
      obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
      rcases ih (m := m) rest h with hit | ⟨len, before⟩
      · exact .inl (.inr hit)
      right
      refine ⟨by simp [len], ?_⟩
      intro z hz
      rcases hz with rfl | hz
      · exact first x h
      exact before z hz

/-- Accept the first k+1 callers in increasing arc distance. At a later snapshot
within one loss window, every closest surviving caller is still linked.
The loss bound is only needed on the installed prefix at the receiver. -/
theorem retained {k : Nat} {inbox : Nat → List Nat}
    (bounds : ∀ i, live i → i < n)
    (received : ∀ i j, live i → live j → call n i j → i ∈ inbox j)
    (sorted : ∀ j, (inbox j).Pairwise (fun i l => dist n i j < dist n l j))
    (valid : ∀ i j, i ∈ inbox j → call n i j)
    (loss : ∀ j, live j → (∀ i ∈ (inbox j).take (k+1), ¬live i) →
      ((inbox j).take (k+1)).length ≤ k)
    (keep : ∀ i j, live i → live j → i ∈ (inbox j).take (k+1) → E i j ∧ E j i)
    (hx : live x) (hy : live y) : Path E x y := by
  refine connected bounds ?_ hx hy
  rintro i j ⟨hi,hj,c,nearest⟩
  rcases prefixCase (m := k+1) (sorted j) (received i j hi hj c) with hit | ⟨len,before⟩
  · exact keep i j hi hj hit
  have small := loss j hj fun z hz alive =>
    Nat.not_lt_of_le (nearest z alive (valid z j (List.mem_of_mem_take hz))) (before z hz)
  omega

open Band

/-- Analysis on a fixed clockwise interval no longer than half a turn.
Time zero here is the snapshot after admission. Ranks change at every exit. -/
structure Interval (k r : Nat) where
  size : Nat → Nat
  edge : Nat → Graph
  wave : ∀ t, Wave (edge t) (size t) (size (t+1)) k
  seed : covers (edge 0) (size 0) (r+k)
  keep : ∀ t a b, a < b → b < size (t+1) →
    (wave t).f b ≤ (wave t).f a + r+k+1 →
    edge t ((wave t).f a) ((wave t).f b) → edge (t+1) a b
  relay : ∀ t, covers (edge t) (size t) r → ∀ a b, a < b → b < size (t+2) →
    ¬ edge (t+1) ((wave (t+1)).f a) ((wave (t+1)).f b) →
    (wave (t+1)).f b ≤ (wave (t+1)).f a+r+k+1 →
    dial (wave t) r ((wave (t+1)).f a) ((wave (t+1)).f b) → edge (t+2) a b

variable {k r : Nat}

/-- A link needed after the transition cannot have been arbitrarily long.
The middle observer may itself depart, hence one extra position. -/
theorem beforeExit {G : Graph} {m : Nat} (w : Wave G n m k)
    (wide : 3*k+1 ≤ r) (band : covers G n r)
    (a b : Nat) (ab : a < b) (hb : b < m) (near : b ≤ a+r) :
    w.f b ≤ w.f a+r+k+1 := by
  apply Classical.byContradiction
  intro h
  have := w.bound b hb
  have c := w.charge a b (r+k+1) (w.f a+r) ab hb (by omega) (by omega) (by
    intro z lo hi ne
    apply band <;> omega)
  split at c <;> omega

theorem Interval.renew (s : Interval k r) (wide : 3*k+1 ≤ r) (t : Nat) :
    covers (s.edge t) (s.size t) r := by
  suffices h : covers (s.edge t) (s.size t) r ∧ covers (s.edge (t+1)) (s.size (t+1)) r from h.1
  induction t with
  | zero =>
    constructor
    · intro a b ab hb near
      exact s.seed a b ab hb (by omega)
    intro a b ab hb near
    have span := liftNear (s.wave 0) s.seed a b ab hb (by omega)
    exact s.keep 0 a b ab hb (by omega) (s.seed _ _ ((s.wave 0).mono a b ab hb)
      ((s.wave 0).bound b hb) span)
  | succ t ih =>
    refine ⟨ih.2, ?_⟩
    intro a b ab hb near
    by_cases e : s.edge (t+1) ((s.wave (t+1)).f a) ((s.wave (t+1)).f b)
    · exact s.keep (t+1) a b ab hb (beforeExit _ wide ih.2 a b ab hb near) e
    apply s.relay t ih.1 a b ab hb e (beforeExit _ wide ih.2 a b ab hb near)
    exact (preserve (s.wave t) (s.wave (t+1)) wide ih.1 ih.2 a b ab hb near).resolve_left
      (fun h => e h.2)

/-- Each closest short arc has just its two endpoints left in its interval.
Different arcs can use different intervals, but all project to the same graph. -/
theorem renewed (wide : 3*k+1 ≤ r) (t : Nat) (bounds : ∀ i, live i → i < n)
    (project : ∀ i j, take n live i j → ∃ s : Interval k r,
      s.size t = 2 ∧ (s.edge t 0 1 → E i j ∧ E j i))
    (hx : live x) (hy : live y) : Path E x y := by
  refine connected bounds ?_ hx hy
  intro i j h
  obtain ⟨s,len,link⟩ := project i j h
  exact link (s.renew wide t 0 1 (by decide) (by omega) (by omega))

end Mesh.Semicircle
