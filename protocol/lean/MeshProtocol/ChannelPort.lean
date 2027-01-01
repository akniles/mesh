import MeshProtocol.ChannelHalf
/-! Parent: exact fresh merger without postulating a known alternative peer. -/
namespace Mesh.Channel.Flood.Half
variable {I : Type} {T s t q pct n : Nat} (F : Run (agent (I:=I)) 1 T) {x y : I}

def Port (t : Nat) (x y : I) := ∃ z, x ≠ z ∧ y ≠ z ∧ F.bond t x z ∧ Learned F (t-T) x z

theorem port (small : F.toTrace.SmallSurvive n) (lt : q < n)
    (dense : F.toTrace.DenseCuts T pct) (pos : 0 < pct) (size : F.toTrace.Size q t)
    (a : F.bond t x y) (xy : x ≠ y) (miss : ¬ Stable F (t-T) t x y) :
    Port F t x y ∨ Port F t y x := by
  apply Classical.byContradiction
  intro no
  have cap : AtMost 2 (F.bond t x) := by
    refine (AtMost.of_list [x,y]).mono ?_
    intro z h
    have p := Spine.spine F small lt ((F.bonds _ _ _).mp h) size
    refine Path.keeps (P:=fun u => u ∈ [x,y]) ?_ p (by simp)
    intro u v e prev
    by_cases g : x = v
    · simp [g]
    by_cases f : y = v
    · simp [f]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at prev
    rcases prev with rfl|rfl
    · exact (no (.inl ⟨v,g,f,e.2.2.1,e.2.2.2⟩)).elim
    · exact (no (.inr ⟨v,f,g,e.2.2.1,e.2.2.2⟩)).elim
  exact miss (Spine.rounded F dense (q:=2) (by simp; omega) cap a xy)

theorem merger (small : F.toTrace.SmallSurvive n) (lt : q < n)
    (dense : F.toTrace.DenseCuts T pct) (pos : 0 < pct) (hp : (100-pct)*(q-1) < 200)
    (size : F.toTrace.Size q (s+T)) (fit : 3 ≤ T) (intro : F.Intro s x y) :
    Path (F.linked (s+T)) x y := by
  have xy := (F.channels s x y ⟨s,by omega,by omega,intro⟩).1
  have a : F.bond (s+T) x y := by
    apply (F.bonds _ _ _).mpr
    rcases intro with h|h; exact .meet h; exact .symm (.meet h)
  by_cases d : Stable F s (s+T) x y
  · exact .single (installed F (trainedIDs F (.inl intro)) d (by omega) (by omega))
  have m : ¬ Stable F (s+T-T) (s+T) x y := by simpa using d
  rcases port F small lt dense pos size a xy m with ⟨z,u,v,b,k⟩|⟨z,u,v,b,k⟩
  · rw [Nat.add_sub_cancel] at k
    exact fresh F dense hp (size _ (Nat.le_refl _)) fit intro b u v k
  · rw [Nat.add_sub_cancel] at k
    exact Path.symm (fun h => (F.transport.2.2.1 _ _ _ h).2.2.2)
      (fresh F dense hp (size _ (Nat.le_refl _)) fit (Or.symm intro) b u v k)
end Mesh.Channel.Flood.Half
