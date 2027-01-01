import MeshProtocol.Flood

namespace MeshProtocol.Splice

variable {α : Type}

/-- Insert the remote segment after `j` entries, stopping at the local horizon. -/
def insertAtCut : Nat → Nat → List α → List α → List α
  | 0, _, _, _ => []
  | n+1, 0, xs, ys => (ys ++ xs).take (n+1)
  | _+1, _+1, [], _ => []
  | n+1, j+1, x::xs, ys => x :: insertAtCut n j xs ys

private theorem front (xs ys : List α) (n b a : Nat) (h : n ≤ b) (g : n ≤ a) :
    (ys.take b ++ xs.take a).take n = (ys ++ xs).take n := by
  induction n generalizing b ys with
  | zero => simp
  | succ n ih =>
    cases ys with
    | nil => simp [List.take_take, Nat.min_eq_left g]
    | cons y ys =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.take_succ_cons, List.cons_append]
        rw [ih ys b (by omega) (by omega)]

/-- In either direction the old view splits into the segment before the cut
and the wraparound segment. No remote length or global position is needed. -/
theorem exactView (pre post remote : List α) (n b : Nat) (h : n ≤ b) :
    insertAtCut n pre.length ((pre ++ post).take n) (remote.take b) =
      (pre ++ remote ++ post).take n := by
  induction pre generalizing n with
  | nil =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.length_nil, List.nil_append, insertAtCut]
      exact front post remote (n+1) b (n+1) h (by omega)
  | cons x pre ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.length_cons, List.cons_append, List.take_succ_cons, insertAtCut]
      rw [ih n (by omega)]

/-- A surviving observer retains enough of a frozen prefix over an epoch.
`row t` lists the still present entries, all linked until the last transition. -/
theorem reserve (row : Nat → List α) (k n : Nat)
    (loss : ∀ t < n, (row t).length ≤ (row (t+1)).length + k) :
    (row 0).length ≤ (row n).length + n*k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (fun t ht => loss t (by omega))
    have := loss n (by omega)
    rw [Nat.succ_mul]
    omega

/-- On an arc longer than direct coverage `h`, offsets `d-h` through `h`
are common neighbors. Count their losses at the surviving introducer. -/
theorem relay (H h k d : Nat) (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (far : h < d) (near : d ≤ H) (row : Nat → List Nat)
    (start : (row 0).length = h+1-(d-h))
    (loss : ∀ t < 4, (row t).length ≤ (row (t+1)).length + k)
    (inside : ∀ i ∈ row 4, d-h ≤ i ∧ i ≤ h) :
    ∃ i ∈ row 4, 0 < i ∧ i < d ∧ i ≤ h ∧ d-i ≤ h := by
  have := reserve row k 4 loss
  cases e : row 4 with
  | nil => rw [e, List.length_nil] at this; omega
  | cons i rest =>
    have hi := inside i (by simp [e])
    exact ⟨i, by simp, by omega⟩

/-- A midpoint surviving the whole epoch can charge losses on both ends
of a long local prefix, even when the reader cannot see its far end. -/
theorem midpoint (H h k d : Nat) (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (far : h < d) (near : d ≤ H) (row : Nat → List Nat)
    (start : (row 0).length = h+1-(d-h))
    (loss : ∀ t < 5, (row t).length ≤ (row (t+1)).length + k)
    (inside : ∀ i ∈ row 5, d-h ≤ i ∧ i ≤ h) :
    ∃ i ∈ row 5, ∀ j ≤ d, i-j ≤ h ∧ j-i ≤ h := by
  have := reserve row k 5 loss
  cases e : row 5 with
  | nil => rw [e, List.length_nil] at this; omega
  | cons i rest =>
    have hi := inside i (by simp [e])
    exact ⟨i, by simp, fun j hj => by omega⟩

private theorem stopAtSelf [DecidableEq α] (x : α) (rest wrap : List α)
    (b : Nat) (fresh : x ∉ rest) :
    (((rest ++ x :: wrap).take b).takeWhile (· != x)) = rest.take b := by
  induction rest generalizing b with
  | nil => cases b <;> simp
  | cons y ys ih =>
    simp at fresh
    cases b with
    | zero => simp
    | succ b => simp [Ne.symm fresh.1, ih b fresh.2]

/-- The prefix through a responding peer and its same-direction packet
recover the frozen view, even when the packet crosses the reader. -/
theorem extendView [DecidableEq α] (x : α) (through rest wrap : List α)
    (H h k b : Nat) (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (reply : h ≤ through.length + k) (packet : h ≤ b) (fresh : x ∉ rest) :
    (through ++ (((rest ++ x :: wrap).take b).takeWhile (· != x))).take H =
      (through ++ rest).take H := by
  rw [stopAtSelf x rest wrap b fresh]
  have cap : H ≤ through.length + b := by omega
  clear reply radius width
  induction through generalizing H with
  | nil => simp at cap; simp [List.take_take, Nat.min_eq_left cap]
  | cons y ys ih =>
    cases H with
    | zero => simp
    | succ n =>
      simp only [List.cons_append, List.take_succ_cons]
      simp at cap
      exact congrArg (List.cons y) (ih n (by omega))

private theorem lastPacket (received : α → Prop) (xs : List α) :
    (∀ y ∈ xs, ¬ received y) ∨ ∃ pre y tail, xs = pre ++ y :: tail ∧
      received y ∧ ∀ z ∈ tail, ¬ received z := by
  classical
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases ih with none | ⟨pre, y, tail, eq, hy, ht⟩
    · by_cases hx : received x
      · exact Or.inr ⟨[], x, xs, rfl, hx, none⟩
      · left; simp [hx]; exact none
    · exact Or.inr ⟨x :: pre, y, tail, by rw [eq]; rfl, hy, ht⟩

/-- A reader surviving the exchange can extend its view from its farthest
reply. Silence is possible only for a short view. The window covers the
whole graph, not just the links used for this direction. -/
theorem replyBound {w : Mesh.World α} {E : Nat → α → α → Prop}
    {W k t : Nat} (pos : 0 < W) (budget : w.Budget E W k)
    (x : α) (xs : List α) (unique : xs.Nodup) (reader : w.live (t+1) x)
    (linked : ∀ y ∈ xs, w.live t y ∧ E t x y)
    (received : α → Prop) (delivery : ∀ y ∈ xs, w.live (t+1) y → received y) :
    ((∀ y ∈ xs, ¬ received y) ∧ xs.length ≤ k) ∨
    ∃ pre y tail, xs = pre ++ y :: tail ∧ received y ∧
      (∀ z ∈ tail, ¬ received z) ∧ xs.length ≤ (pre ++ [y]).length + k := by
  obtain ⟨lost, size, charge⟩ := budget x t
  have count (ys : List α) (sub : ys ⊆ xs) (nd : ys.Nodup)
      (silent : ∀ y ∈ ys, ¬ received y) : ys.length ≤ k := by
    apply Nat.le_trans (nd.length_le_of_subset (l₂ := lost) _) size
    intro y hy
    obtain ⟨live, edge⟩ := linked y (sub hy)
    exact charge t (by omega) (by omega) y (w.earlier (by omega) reader) edge live
      (fun stays => silent y hy (delivery y (sub hy) stays))
  rcases lastPacket received xs with none | ⟨pre, y, tail, eq, hy, silent⟩
  · exact Or.inl ⟨none, count xs (fun _ h => h) unique none⟩
  · right
    refine ⟨pre, y, tail, eq, hy, silent, ?_⟩
    subst xs
    have nd := (List.nodup_append.mp unique).2.1
    have := count tail (by intro z hz; simp [hz]) (List.nodup_cons.mp nd).2 silent
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

end MeshProtocol.Splice
