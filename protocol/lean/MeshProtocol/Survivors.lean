import MeshProtocol.Departures
import MeshProtocol.Neighbors

namespace Mesh.Band

/-- Analysis only: enumerate exactly the online members of one fixed side.
No device needs to know its rank or the size of the side. -/
structure Roster {Id : Type} (w : World Id) (side : Id → Prop) (t : Nat) where
  n : Nat
  name : Nat → Id
  unique : ∀ i j, i < n → j < n → name i = name j → i = j
  members : ∀ u, (∃ i, i < n ∧ name i = u) ↔ side u ∧ w.live t u

namespace Roster
variable {Id : Type} {w : World Id} {side : Id → Prop} {t W k r : Nat}
  {edges : Nat → Id → Id → Prop} (s : Roster w side t)

noncomputable section
open Classical

def kept := (List.range s.n).filter fun i => decide (w.live (t+1) (s.name i))

def back (j : Nat) := s.kept[j]?.getD 0

theorem back_spec (i : Nat) : (∃ j, j < s.kept.length ∧ s.back j = i) ↔
    i < s.n ∧ w.live (t+1) (s.name i) := by
  have h : i ∈ s.kept ↔ i < s.n ∧ w.live (t+1) (s.name i) := by simp [kept]
  rw [← h, List.mem_iff_getElem]
  constructor <;> rintro ⟨j, hj, eq⟩ <;> exact ⟨j, hj, by simpa [back, hj] using eq⟩

theorem bound (j : Nat) (hj : j < s.kept.length) : s.back j < s.n :=
  ((s.back_spec _).mp ⟨j, hj, rfl⟩).1

theorem mono (a b : Nat) (ab : a < b) (hb : b < s.kept.length) : s.back a < s.back b := by
  have p : s.kept.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have ha := Nat.lt_trans ab hb
  simpa [back, ha, hb] using List.pairwise_iff_getElem.mp p a b ha hb ab

def next : Roster w side (t+1) where
  n := s.kept.length
  name j := s.name (s.back j)
  unique := by
    intro i j hi hj eq
    have := s.unique _ _ (s.bound i hi) (s.bound j hj) eq
    rcases Nat.lt_trichotomy i j with h|h|h
    · have := s.mono i j h hj; omega
    · exact h
    · have := s.mono j i h hi; omega
  members := by
    intro u
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨((s.members _).mp ⟨_, s.bound j hj, rfl⟩).1,
        ((s.back_spec _).mp ⟨j, hj, rfl⟩).2⟩
    · rintro ⟨hs, hl⟩
      obtain ⟨i, hi, rfl⟩ := (s.members u).mpr ⟨hs, w.earlier (by omega) hl⟩
      obtain ⟨j, hj, eq⟩ := (s.back_spec i).mpr ⟨hi, hl⟩
      exact ⟨j, hj, congrArg s.name eq⟩

/-- Use both directions so the interval charge never needs an implicit
symmetry assumption on the trace. -/
def graph (e : Nat → Id → Id → Prop) : Graph := fun i j =>
  e t (s.name i) (s.name j) ∧ e t (s.name j) (s.name i)

def wave (pos : 0 < W) (budget : w.Budget edges W k) :
    Wave (s.graph edges) s.n s.next.n k :=
  fromBudget (t := t) pos budget s.name s.unique
    (fun i hi => ((s.members _).mp ⟨i, hi, rfl⟩).2)
    (by
      intro i j _ _ h
      rcases Nat.le_total i j with le|le
      · rw [Nat.min_eq_left le, Nat.max_eq_right le] at h; exact h.1
      · rw [Nat.min_eq_right le, Nat.max_eq_left le] at h; exact h.2)
    s.back s.bound s.mono (fun i hi live => (s.back_spec i).mpr ⟨hi, live⟩)

/-- Two consecutive transitions on the same trace, including any cross links
in the budget. This proves coverage for the computed update; identifying that
update with installed links still requires a message and call implementation. -/
theorem repair (pos : 0 < W) (budget : w.Budget edges W k) (extra : Graph)
    (wide : 3*k+1 ≤ r) (old : covers (s.graph edges) s.n r)
    (now : covers (s.next.graph edges) s.next.n r) :
    covers (localStep (s.wave pos budget) (s.next.wave pos budget) extra r) s.next.next.n r :=
  localPreserve _ _ extra wide old now

/-- An interval of old ranks never spreads out when departures remove entries. -/
theorem contract (i j : Nat) (ij : i ≤ j) (hj : j < s.kept.length) :
    s.back i + (j-i) ≤ s.back j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; simp
  | succ j ih =>
    by_cases h : i = j+1
    · subst i; simp
    have := ih (by omega) (by omega)
    have := s.mono j (j+1) (by omega) hj
    omega

def NearPair (s : Roster w side t) (r : Nat) (a b : Id) :=
  ∃ i j, i < s.n ∧ j < s.n ∧ s.name i = a ∧ s.name j = b ∧ i ≤ j+r ∧ j ≤ i+r

variable {s} {a b : Id}

theorem NearPair.next (h : s.NearPair r a b) (la : w.live (t+1) a)
    (lb : w.live (t+1) b) : s.next.NearPair r a b := by
  obtain ⟨i,j,hi,hj,rfl,rfl,lo,up⟩ := h
  obtain ⟨x,hx,ex⟩ := (s.back_spec i).mpr ⟨hi,la⟩
  obtain ⟨y,hy,ey⟩ := (s.back_spec j).mpr ⟨hj,lb⟩
  refine ⟨x,y,hx,hy,congrArg s.name ex,congrArg s.name ey,?_⟩
  rcases Nat.le_total x y with le|le
  · have := s.contract x y le hy; omega
  · have := s.contract y x le hx; omega

theorem NearPair.link (h : s.NearPair r a b) (ne : a ≠ b)
    (band : covers (s.graph edges) s.n r) : edges t a b := by
  obtain ⟨i,j,hi,hj,rfl,rfl,lo,up⟩ := h
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact (band i j lt hj up).1
  · exact False.elim (ne (congrArg s.name eq))
  · exact (band j i gt hi lo).2

/-- For a contiguous frontier, internal coverage at three snapshots supplies
    all observations for the offer bound. Only initial rank proximity matters;
    intermediate membership and edges are recovered on the same trace. -/
theorem bandOffer (pos : 0 < W) (budget : w.Budget edges W k) (positive : 0 < k)
    {xs : List Id} (distinct : xs.Nodup) (live : ∀ a ∈ xs, w.live t a)
    (stay : Id → Bool) (exactStay : ∀ a ∈ xs, stay a = true ↔ w.live (t+3) a)
    (near : ∀ a ∈ xs.take (5*k+1), ∀ b ∈ xs.take (5*k+1), s.NearPair r a b)
    (first : covers (s.graph edges) s.n r)
    (second : covers (s.next.graph edges) s.next.n r)
    (third : covers (s.next.next.graph edges) s.next.next.n r) :
    (xs.filter stay).take (2*k+1) ⊆ xs.take (5*k+1) := by
  apply offerRange pos budget positive distinct live stay exactStay
  intro i hi a ha b hb ne la lb
  have h := near a ha b hb
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · exact h.link ne first
  · exact (h.next la lb).link ne second
  · exact ((h.next (w.earlier (by omega) la) (w.earlier (by omega) lb)).next la lb).link ne third

end
end Roster
end Mesh.Band
