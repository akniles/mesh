import MeshProtocol.ChannelRetry

namespace Mesh.Channel.Flood
variable {I : Type} {Δ T : Nat} (F : Run (agent (I:=I)) Δ T)
variable {x u v : I} {s : Nat}

theorem forwardIntro (intro : F.intro s u v ∨ F.intro s v u) (fit : Δ ≤ T)
    (known : (x,()) ∈ F.mem (s+1) u) : (x,()) ∈ F.mem (s+Δ+1) v := by
  have ch : F.toTrace.ChannelAt T s u v := ⟨s,Nat.le_refl _,by omega,intro⟩
  let f : Frame I Unit := ⟨F.mem (s+1) u,[]⟩
  have send : .send v true f ∈ F.acts s u := by
    rw [(active F (F.channels _ _ _ ch).2.1).2]
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,(F.external _ _ _ ()).mpr ⟨ch,rfl⟩,List.mem_singleton_self _⟩))
  obtain ⟨i,a⟩ := List.mem_iff_getElem?.mp send
  obtain ⟨t,j,l,b,g,z⟩ := F.exchange intro (Nat.le_refl _) (by omega) a
  obtain ⟨_,_,_,_,_,hi,_⟩ := F.arrives _ _ _ _ _ g
  apply retain F (r:=t+1) _ (by omega)
  have onl := (F.channels t u v ⟨s,by omega,b,intro⟩).2.2
  rw [(active F onl).1]
  exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨_,List.mem_iff_getElem?.mpr ⟨j,z⟩,known⟩))))

/-- The receiving phone can call the sending phone's ordinary neighbour.
No dial between phones and no prior knowledge at the receiver required. -/
theorem bypass (intro : F.intro s u v ∨ F.intro s v u) (fit : Δ+Δ ≤ T)
    (old : F.linked s u x) (still : F.linked (s+T) u x)
    (dir : F.toTrace.Direction (s+Δ) (s+T) v x)
    (safe : ∀ t, s+Δ < t → t ≤ s+T → ¬ F.broken t v x) :
    Path (F.linked (s+T)) u v := by
  have h := forwardIntro F intro (by omega) (remembered F old (Nat.lt_succ_self _))
  obtain ⟨d,l,_,_,e|⟨k,a,b,g⟩⟩ := retry F h (by omega : s+Δ+Δ ≤ s+T) dir
  · exact .next (.next (.here u) still) (F.transport.2.2.1 _ _ _ e).2.2.2
  · exact (safe k (by omega) b g).elim
end Mesh.Channel.Flood
