import MeshProtocol.ChannelPort
/-! Parent: preserve an alternative learned route when a direct direction ceases to be stable. -/
namespace Mesh.Channel.Flood.Half
variable {I : Type} {T s t q pct n : Nat} (F : Run (agent (I:=I)) 1 T) {x y z : I}

def Spare (t : Nat) (x y : I) := ∃ z, x ≠ z ∧ y ≠ z ∧ F.bond t x z ∧ F.bond t y z ∧
  Learned F (t-1) x z ∧ Learned F (t-1) y z

theorem flip (a : Spare F t x y) : Spare F t y x := by
  obtain ⟨z,u,v,b,c,h,g⟩ := a
  exact ⟨z,v,u,c,b,g,h⟩

theorem later {i j : Nat} (h : Learned F i x y) (l : i ≤ j) : Learned F j x y :=
  ⟨retain F h.1 (by omega),retain F h.2 (by omega)⟩

theorem relay (dense : F.toTrace.DenseCuts T pct) (hp : (100-pct)*(q-1) < 200)
    (cap : AtMost q (F.bond t x)) (fit : 3 ≤ T) (lt : T ≤ t)
    (a : F.bond t x y) (xy : x ≠ y) (h : Learned F (t-T) x y)
    (miss : ¬ Stable F (t-T) t x y) (p : Port F t x y)
    (send : F.Intro (t-T) x y ∨ Stable F (t-T) (t-1) x y) : Spare F t x y := by
  obtain ⟨z,u,v,b,k⟩ := p
  have d := other F dense hp cap a b xy u v miss
  have e : ∀ i, t-T+1 ≤ i → i ≤ t → F.linked i x z := fun _ => installed F k d
  have c := (F.bonds t y z).mpr (.trans (.symm ((F.bonds _ _ _).mp a)) ((F.bonds _ _ _).mp b))
  refine ⟨z,u,v,b,c,later F k (by omega),?_,?_⟩
  · rcases send with intro|dir
    · exact retain F (forwardIntro F intro (by omega) k.1) (by omega)
    · have r := ordinary F (installed F h dir (i:=t-T+1) (by omega) (by omega))
        (installed F h dir (by omega) (by omega)) (retain F k.1 (by omega))
      exact retain F r (by omega)
  · have r := ordinary F (e (t-T+1) (by omega) (by omega)) (e _ (by omega) (by omega))
      (retain F h.1 (by omega))
    exact retain F r (by omega)

theorem substitute (small : F.toTrace.SmallSurvive n) (lt : q < n)
    (dense : F.toTrace.DenseCuts T pct) (pos : 0 < pct) (hp : (100-pct)*(q-1) < 200)
    (size : F.toTrace.Size q t) (fit : 3 ≤ T) (step : Spine.Step F t x y)
    (miss : ¬ Stable F (t-T) t x y)
    (send : F.Intro (t-T) x y ∨ Stable F (t-T) (t-1) x y) : Spare F t x y := by
  obtain ⟨l,xy,a,h⟩ := step
  rcases port F small lt dense pos size a xy miss with p|p
  · exact relay F dense hp (size t (by omega) x) fit l a xy h miss p send
  · exact flip F (relay F dense hp (size t (by omega) y) fit l
      ((F.bonds _ _ _).mpr (.symm ((F.bonds _ _ _).mp a))) xy.symm (And.symm h)
      (fun d => miss (Or.symm d)) p (send.imp Or.symm Or.symm))

def Safe (t : Nat) (x y : I) := Spine.Step F t x y ∧
  (¬ Stable F (t-T) t x y → Spare F t x y)

theorem keep (small : F.toTrace.SmallSurvive n) (lt : q < n)
    (dense : F.toTrace.DenseCuts T pct) (pos : 0 < pct) (hp : (100-pct)*(q-1) < 200)
    (size : F.toTrace.Size q (t+1)) (fit : 3 ≤ T) (old : Safe F t x y) : Safe F (t+1) x y := by
  have carry {u v : I} (a : F.bond t u v) (ne : u ≠ v) : F.bond (t+1) u v := by
    obtain ⟨r,w⟩ := small _ _ _ a ne ⟨q,lt,size t (by omega) v⟩
    exact (F.bonds _ _ _).mpr (.keep ((F.bonds _ _ _).mp a) r w)
  obtain ⟨⟨l,xy,a,h⟩,prev⟩ := old
  have step : Spine.Step F (t+1) x y := ⟨by omega,xy,carry a xy,later F h (by omega)⟩
  refine ⟨step,fun miss => ?_⟩
  by_cases d : Stable F (t-T) t x y
  · apply substitute F small lt dense pos hp size fit step miss
    exact .inr (d.imp (fun g i r w => g i (by omega) (by omega))
      (fun g i r w => g i (by omega) (by omega)))
  obtain ⟨z,u,v,b,c,g,j⟩ := prev d
  exact ⟨z,u,v,carry b u,carry c v,later F g (by omega),later F j (by omega)⟩
end Mesh.Channel.Flood.Half
