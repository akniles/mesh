import Std

namespace Mesh.S2

variable {Id : Type}

/-- Reachability in one fixed ordinary graph. -/
inductive Path (E : Id → Id → Prop) (u : Id) : Id → Prop where
  | here : Path E u u
  | step {v w} : Path E u v → E v w → Path E u w

/-- The finite carrier describes the input, not a local directory. -/
structure Net (Id : Type) where
  nodes : List Id
  inhabited : nodes ≠ []
  edge : Id → Id → Prop
  ends : ∀ {u v}, edge u v → u ∈ nodes ∧ v ∈ nodes ∧ u ≠ v
  flip : ∀ {u v}, edge u v → edge v u
  connected : ∀ {u v}, u ∈ nodes → v ∈ nodes → Path edge u v

namespace Net
variable (G : Net Id)

/-- Membership in the local list at u. No calls or closures in preparation. -/
def prep (G : Net Id) : Nat → Id → Id → Prop
  | 0, u, z => z = u ∨ G.edge u z
  | t+1, u, z => G.prep t u z ∨ ∃ v, G.edge v u ∧ G.prep t v z

def Ready (t : Nat) := ∀ u ∈ G.nodes, ∀ z, G.prep t u z ↔ z ∈ G.nodes

theorem sound {u z : Id} {t : Nat} (hu : u ∈ G.nodes) (h : G.prep t u z) :
    z ∈ G.nodes := by
  induction t generalizing u with
  | zero =>
    rw [prep] at h
    rcases h with rfl | e
    · exact hu
    · exact (G.ends e).2.1
  | succ t ih =>
    rw [prep] at h
    rcases h with old | ⟨v, e, msg⟩
    · exact ih hu old
    · exact ih (G.ends e).1 msg

theorem spread {z u : Id} (p : Path G.edge z u) :
    ∃ b, ∀ t ≥ b, G.prep t u z := by
  induction p with
  | here =>
    refine ⟨0, fun t _ => ?_⟩
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih => exact Or.inl (ih (Nat.zero_le _))
  | step p e ih =>
    obtain ⟨b, h⟩ := ih
    refine ⟨b+1, fun t ht => ?_⟩
    cases t with
    | zero => omega
    | succ t => exact Or.inr ⟨_, e, h t (by omega)⟩

private theorem uniform (xs : List Id) (P : Id → Nat → Prop)
    (h : ∀ x ∈ xs, ∃ b, ∀ t ≥ b, P x t) :
    ∃ b, ∀ t ≥ b, ∀ x ∈ xs, P x t := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := h x (by simp)
    obtain ⟨b, hb⟩ := ih fun y hy => h y (by simp [hy])
    refine ⟨max a b, fun t ht y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | mem
    · exact ha t (by omega)
    · exact hb t (by omega) y mem

/-- One finite bound for all receivers and origins, even with arbitrary extra waiting. -/
theorem prepared : ∃ b, ∀ t ≥ b, G.Ready t := by
  apply uniform G.nodes (fun u t => ∀ z, G.prep t u z ↔ z ∈ G.nodes)
  intro u hu
  obtain ⟨b, hb⟩ := uniform G.nodes (fun z t => G.prep t u z)
    (fun _ hz => G.spread (G.connected hz hu))
  exact ⟨b, fun t ht z => ⟨G.sound hu, hb t ht z⟩⟩

end Net
end Mesh.S2
