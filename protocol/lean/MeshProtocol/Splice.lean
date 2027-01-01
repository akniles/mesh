import Std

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

end MeshProtocol.Splice
