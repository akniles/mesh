import Mathlib
import MeshProtocol.Graph

/-!
# An expanding graph stays connected when a locally sparse set is removed

`adj` is a symmetric relation on a finite set `V` of `N` nodes. Every set of at most half
of the nodes has at least `γ * |S|` links leaving it. The set `X` of removed nodes is sparse:
every remaining node has at most `k < γ` neighbours in `X`. Then any two remaining nodes
are joined by a path that avoids `X`.
-/

namespace Mesh

open Classical

variable {V : Type} [Fintype V]

/-- Number of links from inside `S` to outside `S`. -/
noncomputable def leaving (adj : V → V → Prop) (S : Finset V) : ℕ :=
  ((S ×ˢ Sᶜ).filter (fun p => adj p.1 p.2)).card

/-- The graph expands: every nonempty set of at most half of the nodes has
at least `γ` links leaving it per node. -/
def Expanding (adj : V → V → Prop) (γ : ℝ) : Prop :=
  ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V → γ * S.card ≤ leaving adj S

/-- Every node outside `X` has at most `k` neighbours in `X`. -/
def SparseIn (adj : V → V → Prop) (X : Finset V) (k : ℕ) : Prop :=
  ∀ x, x ∉ X → (X.filter (fun y => adj x y)).card ≤ k

/-- A set of surviving nodes that one cannot leave by a link without going into `X`. -/
def ClosedOutside (adj : V → V → Prop) (X C : Finset V) : Prop :=
  (∀ x ∈ C, x ∉ X) ∧ ∀ x ∈ C, ∀ y, y ∉ X → adj x y → y ∈ C

/-- Claim 1: a nonempty closed set of surviving nodes is more than half of all nodes. -/
theorem closed_more_than_half {adj : V → V → Prop} {γ : ℝ} {X : Finset V} {k : ℕ}
    (hE : Expanding adj γ) (hK : SparseIn adj X k) (hkγ : (k : ℝ) < γ)
    {C : Finset V} (hC : ClosedOutside adj X C) (hne : C.Nonempty) :
    Fintype.card V < 2 * C.card := by
  by_contra hbig
  have hpos : 0 < C.card := Finset.card_pos.mpr hne
  have hlow := hE C hpos (by omega)
  -- the links leaving `C`, counted node by node
  have hsum : leaving adj C = ∑ x ∈ C, (Cᶜ.filter (fun y => adj x y)).card := by
    unfold leaving
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  -- each of them leads into `X`, and a node has at most `k` of those
  have hone : ∀ x ∈ C, (Cᶜ.filter (fun y => adj x y)).card ≤ k := by
    intro x hx
    refine le_trans (Finset.card_le_card ?_) (hK x (hC.1 x hx))
    intro y hy
    rw [Finset.mem_filter, Finset.mem_compl] at hy
    rw [Finset.mem_filter]
    refine ⟨?_, hy.2⟩
    by_contra hyX
    exact hy.1 (hC.2 x hx y hyX hy.2)
  have hle : leaving adj C ≤ k * C.card := by
    rw [hsum]
    calc ∑ x ∈ C, (Cᶜ.filter (fun y => adj x y)).card ≤ ∑ _x ∈ C, k := Finset.sum_le_sum hone
      _ = k * C.card := by simp [mul_comm]
  have hle' : (leaving adj C : ℝ) ≤ k * C.card := by exact_mod_cast hle
  have hcpos : (0 : ℝ) < C.card := by exact_mod_cast hpos
  nlinarith

/-- The nodes reachable from `u` without touching `X`. -/
noncomputable def reach (adj : V → V → Prop) (X : Finset V) (u : V) : Finset V :=
  Finset.univ.filter (fun v => Path (fun a b => a ∉ X ∧ b ∉ X ∧ adj a b) u v)

/-- Claim 2: two surviving nodes are joined by a path that avoids `X`. -/
theorem connected_after_removal {adj : V → V → Prop} (hsymm : ∀ {a b}, adj a b → adj b a)
    {γ : ℝ} {X : Finset V} {k : ℕ}
    (hE : Expanding adj γ) (hK : SparseIn adj X k) (hkγ : (k : ℝ) < γ)
    {u v : V} (hu : u ∉ X) (hv : v ∉ X) :
    Path (fun a b => a ∉ X ∧ b ∉ X ∧ adj a b) u v := by
  let Step : V → V → Prop := fun a b => a ∉ X ∧ b ∉ X ∧ adj a b
  -- the reachable set of a surviving node is closed and nonempty
  have hclosed : ∀ w, w ∉ X → ClosedOutside adj X (reach adj X w) := by
    intro w hw
    refine ⟨?_, ?_⟩
    · intro x hx hxX
      simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      cases hx with
      | here => exact hw hxX
      | next _ h => exact h.2.1 hxX
    · intro x hx y hy hxy
      simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hxX : x ∉ X := by
        cases hx with
        | here => exact hw
        | next _ h => exact h.2.1
      exact Path.next hx ⟨hxX, hy, hxy⟩
  have hne : ∀ w, w ∉ X → (reach adj X w).Nonempty := fun w _ =>
    ⟨w, by simp [reach, Path.here]⟩
  have h1 := closed_more_than_half hE hK hkγ (hclosed u hu) (hne u hu)
  have h2 := closed_more_than_half hE hK hkγ (hclosed v hv) (hne v hv)
  -- two sets of more than half of the nodes meet
  have hmeet : ((reach adj X u) ∩ (reach adj X v)).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_union_add_card_inter (reach adj X u) (reach adj X v)
    have := Finset.card_le_univ (reach adj X u ∪ reach adj X v)
    omega
  obtain ⟨m, hm⟩ := hmeet
  simp only [reach, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  obtain ⟨hum, hvm⟩ := hm
  exact (Path.trans hum (Path.symm (fun h => ⟨h.2.1, h.1, hsymm h.2.2⟩) hvm))

end Mesh
