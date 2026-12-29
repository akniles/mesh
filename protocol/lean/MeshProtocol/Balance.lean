import Mathlib.Tactic.Ring

/-!
# Groups stay almost equal

The groups are the corners of a cube with `D` dimensions. In every round each
group shares its nodes equally with its neighbour in one dimension, and the
dimensions take turns. Meanwhile the environment takes nodes away and new nodes
come, as unevenly as it likes. The groups still never differ by more than a
limit that depends only on `D` and on the changes in one group in one round.
-/

namespace Mesh

/-- A corner of the cube: one bit for every dimension. -/
abbrev Corner (D : Nat) := Fin D → Bool

/-- The neighbour of `x` in the dimension `i`. -/
def Corner.across (x : Corner D) (i : Fin D) : Corner D :=
  Function.update x i (!x i)

/-- One round. `before` and `after` are the numbers of nodes in the groups.
Every group shares equally with its neighbour in the dimension `i`, then loses
at most `loss` nodes and gets at most `gain` new ones. -/
def ShareRound (loss gain : Int) (i : Fin D) (before after : Corner D → Int) : Prop :=
  ∃ shared : Corner D → Int, ∀ x,
    shared x + shared (x.across i) = before x + before (x.across i) ∧
    shared x ≤ shared (x.across i) + 1 ∧
    shared x - loss ≤ after x ∧ after x ≤ shared x + gain

/-- After `m` rounds, two groups that differ only in the dimensions used in these
rounds have almost the same number of nodes, whatever it was at the beginning. -/
theorem almost_equal_after {loss gain : Int} (dimension : Nat → Fin D)
    (size : Nat → Corner D → Int)
    (rounds : ∀ r, ShareRound loss gain (dimension r) (size r) (size (r + 1)))
    (start m : Nat) (x y : Corner D)
    (same : ∀ i, (∀ j < m, dimension (start + j) ≠ i) → x i = y i) :
    size (start + m) x ≤ size (start + m) y + m * (loss + gain + 1) := by
  induction m generalizing x y with
  | zero =>
    have : x = y := funext fun i => same i (by simp)
    simp [this]
  | succ m ih =>
    obtain ⟨i, hi⟩ : ∃ i, i = dimension (start + m) := ⟨_, rfl⟩
    -- Compare the halves of the two pairs that lie on the same side.
    have half : ∀ b, size (start + m) (Function.update x i b) ≤
        size (start + m) (Function.update y i b) + m * (loss + gain + 1) := by
      intro b
      apply ih
      intro j unused
      by_cases h : j = i
      · subst h; simp
      · simp only [Function.update_of_ne h]
        refine same j fun j' hj' => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h' | h'
        · exact unused j' h'
        · exact h' ▸ hi ▸ Ne.symm h
    have pair : ∀ z : Corner D, size (start + m) z + size (start + m) (z.across i) =
        size (start + m) (Function.update z i false) +
        size (start + m) (Function.update z i true) := by
      intro z
      have own : Function.update z i (z i) = z := Function.update_eq_self i z
      cases h : z i <;> rw [h] at own <;> simp only [Corner.across, h, own, Bool.not_false,
        Bool.not_true]
      exact Int.add_comm _ _
    have round := rounds (start + m)
    rw [← hi] at round
    obtain ⟨shared, all⟩ := round
    obtain ⟨sumX, nearX, _, upX⟩ := all x
    obtain ⟨sumY, _, lowY, _⟩ := all y
    have nearY := (all (y.across i)).2.1
    rw [show (y.across i).across i = y by simp [Corner.across]] at nearY
    have pairX := pair x
    have pairY := pair y
    have half0 := half false
    have half1 := half true
    have expand : ((m + 1 : Nat) : Int) * (loss + gain + 1) =
        m * (loss + gain + 1) + (loss + gain + 1) := by push_cast; ring
    rw [expand, ← Nat.add_assoc]
    generalize (m : Int) * (loss + gain + 1) = c at *
    omega

/-- When the dimensions take turns, from round `D` on no two groups ever differ
by more than `D * (loss + gain + 1)` nodes. -/
theorem always_almost_equal {loss gain : Int} (hD : 0 < D) (size : Nat → Corner D → Int)
    (rounds : ∀ r, ShareRound loss gain ⟨r % D, Nat.mod_lt r hD⟩ (size r) (size (r + 1)))
    (r : Nat) (late : D ≤ r) (x y : Corner D) :
    size r x ≤ size r y + D * (loss + gain + 1) := by
  have := almost_equal_after (fun r => ⟨r % D, Nat.mod_lt r hD⟩) size rounds (r - D) D x y ?_
  · rwa [Nat.sub_add_cancel late] at this
  · -- In any `D` rounds in a row every dimension is used.
    intro i unused
    have hi := i.isLt
    have hs := Nat.mod_lt (r - D) hD
    refine absurd (Fin.ext ?_) (unused ((i + D - (r - D) % D) % D) (Nat.mod_lt _ hD))
    show (r - D + (i + D - (r - D) % D) % D) % D = i
    rw [Nat.add_mod, Nat.mod_mod]
    rw [← Nat.add_mod_mod, Nat.mod_mod, Nat.add_mod_mod,
      show (r - D) % D + (i + D - (r - D) % D) = i + D by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]

end Mesh
