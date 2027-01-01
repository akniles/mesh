import MeshProtocol.ChannelRolling

namespace Mesh.Channel.Flood
variable {I : Type} {Δ T : Nat} (F : Run (agent (I:=I)) Δ T)
variable {s D : Nat} {u v : I}

/-- A direct training event; no assumption that arbitrary bonded peers know one another. -/
def Trained (s : Nat) (u v : I) := F.Intro s u v ∨ F.toTrace.Back T s u v ∨ F.toTrace.Back T s v u

theorem trainedIDs (a : Trained F s u v) :
    (v,()) ∈ F.mem (s+1) u ∧ (u,()) ∈ F.mem (s+1) v := by
  have old {x y : I} (b : F.toTrace.Back T s x y) :
      (y,()) ∈ F.mem (s+1) x ∧ (x,()) ∈ F.mem (s+1) y := by
    obtain ⟨p,h,l,_⟩ := b.1
    exact ⟨remembered F h (by omega),remembered F (F.transport.2.2.1 _ _ _ h).2.2.2 (by omega)⟩
  rcases a with h|h|h
  · exact ⟨channelMemory F ⟨s,by omega,by omega,h⟩,
      channelMemory F ⟨s,by omega,by omega,Or.symm h⟩⟩
  · exact old h
  · exact (old h).symm

def Learned (s : Nat) (u v : I) :=
  (v,()) ∈ F.mem (s+1) u ∧ (u,()) ∈ F.mem (s+1) v

def Stable (s D : Nat) (u v : I) :=
  F.toTrace.Direction s D u v ∨ F.toTrace.Direction s D v u

theorem stableRecent (a : Learned F s u v) (dir : Stable F s D u v) {t : Nat}
    (lo : s+Δ ≤ t) (hi : t ≤ D) : ∃ d, t-Δ < d ∧ d ≤ t ∧ F.linked d u v := by
  obtain ⟨x,y⟩ := a
  exact recent F (by omega) (retain F x (by omega)) (retain F y (by omega))
    (Or.imp (fun g i l h => g i (by omega) (by omega))
      (fun g i l h => g i (by omega) (by omega)) dir)

/-- Any failure to have the entire star installed at a sample costs the centre
    one change strictly inside its last retry interval. -/
theorem spanLoss (a : Learned F s u v) (dir : Stable F s D u v) {t : Nat}
    (lo : s+Δ ≤ t) (hi : t ≤ D) (miss : ¬ F.linked t u v) :
    ∃ j, t-Δ < j ∧ j < t ∧ F.Near j u (.broken v) := by
  obtain ⟨d,l,h,e⟩ := stableRecent F a dir lo hi
  have live : ∀ i, d ≤ i → i ≤ t → F.online i u ∧ F.online i v := by
    intro i il ih
    rcases dir with g|g
    · exact (F.directs _ _ _ (g i (by omega) (by omega))).2
    exact (F.directs _ _ _ (g i (by omega) (by omega))).2.symm
  obtain ⟨j,b,c,z,_⟩ := firstLoss F e h live miss
  exact ⟨j,by omega,c,z⟩

/-- Count distinct failed samples, not missing peers. -/
theorem simultaneous {k : Nat} (few : F.FewChanges k) (room : (k+1)*Δ ≤ T)
    (le : s+(k+1)*Δ ≤ D) (u : I) (P : I → Prop)
    (trained : ∀ v, P v → Learned F s u v) (stable : ∀ v, P v → Stable F s D u v) :
    ∃ t, s+Δ ≤ t ∧ t ≤ s+(k+1)*Δ ∧ ∀ v, P v → F.linked t u v := by
  apply Classical.byContradiction
  intro bad
  have count (n : Nat) (hn : n ≤ k+1) : ∃ L : List (Nat × Run.Change I),
      L.Nodup ∧ L.length = n ∧ ∀ p ∈ L, s ≤ p.1 ∧ p.1 < s+n*Δ ∧ F.Near p.1 u p.2 := by
    induction n with
    | zero => exact ⟨[],by simp⟩
    | succ n ih =>
      obtain ⟨L,nd,len,ok⟩ := ih (by omega)
      have lim := Nat.mul_le_mul_right Δ hn
      rw [Nat.succ_mul n] at lim ⊢
      have fail : ∃ v, P v ∧ ¬ F.linked (s+(n*Δ+Δ)) u v := by
        apply Classical.byContradiction
        intro good
        exact bad ⟨_,by omega,by omega,fun v p => Classical.byContradiction fun m => good ⟨v,p,m⟩⟩
      obtain ⟨v,p,m⟩ := fail
      obtain ⟨j,l,h,c⟩ := spanLoss F (trained v p) (stable v p) (by omega) (by omega) m
      refine ⟨(j,.broken v)::L,List.nodup_cons.mpr ⟨?_,nd⟩,by simp [len],?_⟩
      · intro mem
        have lt : j < s+n*Δ := (ok _ mem).2.1
        omega
      intro x hx
      rcases List.mem_cons.mp hx with rfl|b
      · exact ⟨by dsimp; omega,h,c⟩
      obtain ⟨i,g,f⟩ := ok x b
      exact ⟨i,by omega,f⟩
  obtain ⟨L,nd,len,ok⟩ := count (k+1) (by omega)
  have cap := few s u L nd (by
    intro x hx
    obtain ⟨l,h,c⟩ := ok x hx
    exact ⟨l,by omega,c⟩)
  omega
end Mesh.Channel.Flood
