import MeshProtocol.Semicircle

namespace Mesh.Halves

/-- One fixed half of each archive. The Boolean chooses the network.
Front uses a zero-based inclusive cutoff. Time starts at bridge installation. -/
structure Renewal (k : Nat) where
  front : Bool → Nat → Nat → Nat → Prop
  edge : Bool → Nat → Nat → Nat → Prop
  mono : ∀ b t i j x, i ≤ j → front b t i x → front b t j x
  pull : ∀ b t i x, i ≤ 4*k → front b (t+1) i x → front b t (i+k) x
  witness : ∀ b t i x, front b (t+1) i x →
    ∃ a, front b t k a ∧ front b (t+1) k a
  flip : ∀ b t x y, edge b t x y → edge (!b) t y x
  keep : ∀ b t x y, edge b t x y → front b (t+1) k x →
    front (!b) (t+1) k y → edge b (t+1) x y
  mail : ∀ b t a y x, front b t k a → front b (t+1) k a →
    edge b t a y → front b t (5*k) x → front b (t+2) (3*k) x →
    front (!b) (t+2) k y → edge b (t+2) x y
  seed : ∀ b x y, front b 0 k x → front (!b) 0 (3*k) y → edge b 0 x y

variable {k : Nat} (s : Renewal k)

/-- The narrow end sends its local list and becomes the wide end. -/
theorem rectangle (n : Nat) : ∀ b x y, s.front b (2*n) k x →
    s.front (!b) (2*n) (3*k) y → s.edge b (2*n) x y := by
  induction n with
  | zero => exact s.seed
  | succ n ih =>
    rw [Nat.mul_succ]
    intro b x y hx hy
    have py := s.pull _ _ _ _ (by omega) hy
    obtain ⟨a,ha,stay⟩ := s.witness _ _ _ _ py
    have px := s.pull _ _ _ _ (by omega) hx
    have old := s.pull _ _ _ _ (by omega) px
    have base := ih (!b) a x ha (by simp; exact s.mono _ _ _ _ _ (by omega) old)
    have link := s.mail (!b) (2*n) a x y ha stay base
      (s.mono _ _ _ _ _ (by omega) (s.pull _ _ _ _ (by omega) py)) hy (by simpa using hx)
    simpa using s.flip _ _ _ _ link

/-- Intermediate snapshots need no new calls. Empty halves impose no obligation. -/
theorem crossing (t : Nat) (x y : Nat) (hx : s.front false t k x)
    (hy : s.front true t k y) : ∃ a b, s.edge false t a b := by
  obtain ⟨n,h⟩ : ∃ n, t = 2*n ∨ t = 2*n+1 := ⟨t/2, by omega⟩
  rcases h with rfl | rfl
  · exact ⟨x,y,rectangle s n false x y hx (s.mono true _ _ _ _ (by omega) hy)⟩
  obtain ⟨a,ha,la⟩ := s.witness _ _ _ _ hx
  obtain ⟨b,hb,lb⟩ := s.witness _ _ _ _ hy
  exact ⟨a,b,s.keep false _ _ _ (rectangle s n false a b ha
    (s.mono true _ _ _ _ (by omega) hb)) la lb⟩

end Mesh.Halves
