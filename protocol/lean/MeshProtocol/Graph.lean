import MeshProtocol.Count

/-!
# One moment of the network

Definitions from the section "What is known" of the README: a graph, losses,
which losses are permitted, and when a graph survives them. No time here.
**These are the definitions to read; the other files only prove things.**
-/

namespace Mesh

/-- Nodes and links between them. A link has no direction, and no node is linked with itself. -/
structure Graph (Node : Type) where
  Linked : Node → Node → Prop
  symm : ∀ {a b}, Linked a b → Linked b a
  irrefl : ∀ a, ¬ Linked a a

/-- One can come from `a` to `b` by steps of the relation `Step`. -/
inductive Path (Step : α → α → Prop) : α → α → Prop
  | here (a) : Path Step a a
  | next {a b c} : Path Step a b → Step b c → Path Step a c

/-- Nodes that went offline and links that broke, all at once. -/
structure Loss (G : Graph Node) where
  Offline : Node → Prop
  Broken : Node → Node → Prop
  symm : ∀ {a b}, Broken a b → Broken b a
  isLink : ∀ {a b}, Broken a b → G.Linked a b

/-- The losses near `v`: `inl u` is the lost node `u`, which is `v` or its neighbour;
`inr u` is the broken link between `v` and `u`. -/
def Loss.Near {G : Graph Node} (loss : Loss G) (v : Node) : Node ⊕ Node → Prop
  | .inl u => loss.Offline u ∧ (u = v ∨ G.Linked v u)
  | .inr u => loss.Broken v u

/-- At most `k` losses near any one node. The total number has no limit. -/
def Loss.Permitted {G : Graph Node} (loss : Loss G) (k : Nat) : Prop :=
  ∀ v, AtMost k (loss.Near v)

/-- The links that are left. -/
def Loss.Left {G : Graph Node} (loss : Loss G) (a b : Node) : Prop :=
  G.Linked a b ∧ ¬ loss.Broken a b ∧ ¬ loss.Offline a ∧ ¬ loss.Offline b

/-- After every permitted loss, all nodes that are still online are in one component. -/
def Graph.Robust (G : Graph Node) (k : Nat) : Prop :=
  ∀ loss : Loss G, loss.Permitted k →
    ∀ a b, ¬ loss.Offline a → ¬ loss.Offline b → Path loss.Left a b

namespace Path

theorem trans {Step : α → α → Prop} (first : Path Step a b) (second : Path Step b c) :
    Path Step a c := by
  induction second with
  | here => exact first
  | next _ step ih => exact ih.next step

theorem single {Step : α → α → Prop} (step : Step a b) : Path Step a b :=
  (here a).next step

theorem symm {Step : α → α → Prop} (back : ∀ {a b}, Step a b → Step b a)
    (path : Path Step a b) : Path Step b a := by
  induction path with
  | here => exact here _
  | next _ step ih => exact (single (back step)).trans ih

/-- What every step keeps, the whole path keeps. -/
theorem keeps {Step : α → α → Prop} {P : α → Prop} (step : ∀ {a b}, Step a b → P a → P b)
    (path : Path Step a b) (start : P a) : P b := by
  induction path with
  | here => exact start
  | next _ s ih => exact step s ih

end Path
end Mesh
