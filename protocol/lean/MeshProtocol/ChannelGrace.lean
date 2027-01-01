import MeshProtocol.ChannelBatchScope
import MeshProtocol.ChannelRetry

namespace Mesh.Channel.Flood
variable {I : Type} {Δ T : Nat} (F : Run (agent (I:=I)) Δ T)
variable {u v : I} {s d D : Nat}

theorem installed (a : Attempt F s d u v) : F.linked d u v := by
  obtain ⟨i,c,h⟩ := a
  have g := F.handshake c h
  have l := g.1
  have onl := (F.directs _ _ _ (g.2.2 d (by omega) (by omega))).2
  cases d with
  | zero => omega
  | succ t => exact (F.next t u v).mpr ⟨onl.1,onl.2,noClose F _ _ _,noClose F _ _ _,
      .inr ⟨s,i,(),.inl ⟨c,h⟩⟩⟩

theorem firstLoss (a : F.linked d u v) (le : d ≤ D)
    (live : ∀ t, d ≤ t → t ≤ D → F.online t u ∧ F.online t v)
    (miss : ¬ F.linked D u v) : ∃ t, d ≤ t ∧ t < D ∧ F.Near t u (.broken v) ∧
      ¬ F.linked (t+1) u v ∧ ∀ j, d ≤ j → j ≤ t → F.linked j u v := by
  induction D using Nat.strongRecOn with
  | ind D ih =>
    by_cases earlier : ∃ j, d ≤ j ∧ j < D ∧ ¬ F.linked j u v
    · obtain ⟨j,l,h,m⟩ := earlier
      obtain ⟨t,b,c,f⟩ := ih j h l (fun k lo hi => live k lo (by omega)) m
      exact ⟨t,b,by omega,f⟩
    have ne : d ≠ D := fun e => miss (e ▸ a)
    cases D with
    | zero => omega
    | succ t =>
      have pre : ∀ j, d ≤ j → j ≤ t → F.linked j u v := fun j l h =>
        Classical.byContradiction fun z => earlier ⟨j,l,by omega,z⟩
      have old := pre t (by omega) (by omega)
      obtain ⟨x,y⟩ := live (t+1) le (by omega)
      refine ⟨t,by omega,by omega,⟨old,x,y,?_⟩,miss,pre⟩
      exact Classical.byContradiction fun h => miss ((F.next _ _ _).mpr
        ⟨x,y,noClose F _ _ _,noClose F _ _ _,.inl ⟨old,h⟩⟩)

theorem backCharge (back : F.toTrace.Back T s u v) (safe : Δ ≤ T)
    (miss : ¬ F.linked (s+T) u v) :
    ∃ d t, s+T-Δ < d ∧ d ≤ t ∧ t < s+T ∧ F.Near t u (.broken v) ∧
      ¬ F.linked (t+1) u v ∧ ∀ j, d ≤ j → j ≤ t → F.linked j u v := by
  obtain ⟨k,l,h,a,_⟩ := backRetry F back (r:=s+T-Δ) (by omega) (by omega)
  have start : F.linked k u v := a.elim (installed F) (fun b =>
    (F.transport.2.2.1 _ _ _ (installed F b)).2.2.2)
  have live : ∀ t, k ≤ t → t ≤ s+T → F.online t u ∧ F.online t v := by
    intro t lo hi
    rcases back.2 with g|g
    · exact (F.directs _ _ _ (g t (by omega) hi)).2
    exact (F.directs _ _ _ (g t (by omega) hi)).2.symm
  obtain ⟨t,b,c,f⟩ := firstLoss F start (by omega) live miss
  exact ⟨k,t,l,b,c,f⟩
end Mesh.Channel.Flood
