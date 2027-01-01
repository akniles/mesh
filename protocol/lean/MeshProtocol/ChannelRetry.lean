import MeshProtocol.ChannelEffective
import MeshProtocol.ChannelFlood
import MeshProtocol.ChannelReturn

namespace Mesh.Channel.Flood
variable {I : Type} {Δ T : Nat} (F : Run (agent (I:=I)) Δ T)
variable {u v : I} {r s t d : Nat}

theorem retain (h : (v,()) ∈ F.mem r u) (le : r ≤ t) : (v,()) ∈ F.mem t u := by
  induction le with
  | refl => exact h
  | @step k _ ih =>
    by_cases onl : F.online k u
    · rw [(active F onl).1]
      exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl ih)))
    · rw [(F.sleeps _ _ onl).1]; exact ih

theorem remembered (h : F.linked r u v) (le : r < t) : (v,()) ∈ F.mem t u := by
  apply retain F (r:=r+1) _ le
  rw [(active F (F.transport.2.2.1 _ _ _ h).2.1).1]
  exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨_,(F.ordinary _ _ _ _).mpr ⟨h,Effective.addressMatch F _ _ _⟩,List.mem_singleton_self _⟩))))

def Attempt (s d : Nat) (u v : I) := ∃ i, (F.acts s u)[i]? = some (.call (v,())) ∧
  F.finish u s i = some d

theorem retry (known : (v,()) ∈ F.mem (s+1) u) (bound : s+Δ ≤ t)
    (dir : F.toTrace.Direction s t u v) :
    ∃ d, s < d ∧ d ≤ s+Δ ∧ Attempt F s d u v ∧
      (F.linked t u v ∨ ∃ k, d < k ∧ k ≤ t ∧ F.broken k u v) := by
  obtain ⟨i,d,a,h,l,b⟩ := ready F known (fun k lo hi => dir k lo (Nat.le_trans hi bound))
  refine ⟨d,l,b,⟨i,a,h⟩,?_⟩
  by_cases bad : ∃ k, d < k ∧ k ≤ t ∧ F.broken k u v
  · exact .inr bad
  left
  have step (k : Nat) (lo : d ≤ k+1) (hi : k+1 ≤ t) (prev : k+1 = d ∨ F.linked k u v) :
      F.linked (k+1) u v := by
    have onl := (F.directs _ _ _ (dir _ (by omega) hi)).2
    refine (F.next _ _ _).mpr ⟨onl.1,onl.2,noClose F _ _ _,noClose F _ _ _,?_⟩
    by_cases eq : k+1 = d
    · exact .inr ⟨s,i,(),.inl ⟨a,by rw [eq]; exact h⟩⟩
    exact .inl ⟨prev.resolve_left eq,fun e => bad ⟨_,by omega,hi,e⟩⟩
  suffices ∀ k, d ≤ k → k ≤ t → F.linked k u v from this t (by omega) (Nat.le_refl _)
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro lo hi
    apply step k lo hi
    by_cases e : k+1 = d
    · exact .inl e
    exact .inr (ih (by omega) (by omega))

theorem backRetry (back : F.toTrace.Back T s u v) (lo : s ≤ r) (safe : r+Δ ≤ s+T) :
    ∃ d, r < d ∧ d ≤ r+Δ ∧ (Attempt F r d u v ∨ Attempt F r d v u) ∧
      (F.linked (s+T) u v ∨ ∃ k, d < k ∧ k ≤ s+T ∧ F.broken k u v) := by
  obtain ⟨⟨p,h,lt,_⟩,dir⟩ := back
  rcases dir with f|f
  · obtain ⟨d,a,b,c,g⟩ := retry F (remembered F h (by omega : p < r+1)) safe
      (fun k l => f k (Nat.le_trans lo l))
    exact ⟨d,a,b,.inl c,g⟩
  · have rev := (F.transport.2.2.1 _ _ _ h).2.2.2
    obtain ⟨d,a,b,c,g⟩ := retry F (remembered F rev (by omega : p < r+1)) safe
      (fun k l => f k (Nat.le_trans lo l))
    refine ⟨d,a,b,.inr c,?_⟩
    rcases g with e|⟨k,l,j,z⟩
    · exact .inl (F.transport.2.2.1 _ _ _ e).2.2.2
    exact .inr ⟨k,l,j,(F.breaks _ _ _).mp z⟩
end Mesh.Channel.Flood
