import MeshProtocol.ChannelCarry
/-! Parent: unit-delay recovery with one missing stable neighbour per device. -/
namespace Mesh.Channel.Flood.Half
variable {I : Type} {T t q pct n : Nat} (F : Run (agent (I:=I)) 1 T) {x y : I}

theorem safePath (small : F.toTrace.SmallSurvive n) (lt : q < n)
    (dense : F.toTrace.DenseCuts T pct) (pos : 0 < pct) (hp : (100-pct)*(q-1) < 200)
    (fit : 3 ≤ T) (b : F.toTrace.Obl T t x y) (size : F.toTrace.Size q t) :
    Path (Safe F t) x y := by
  induction b with
  | self => exact .here _
  | @meet s u v h =>
    by_cases ne : u = v
    · subst v; exact .here _
    have step : Spine.Step F (s+T) u v := by
      refine ⟨by omega,ne,(F.bonds _ _ _).mpr (.meet h),?_⟩
      rw [Nat.add_sub_cancel]; exact trainedIDs F (.inl (.inl h))
    refine .single ⟨step,fun m => substitute F small lt dense pos hp size fit step m (.inl ?_)⟩
    rw [Nat.add_sub_cancel]; exact .inl h
  | @back s u v h =>
    by_cases ne : u = v
    · subst v; exact .here _
    refine .single ⟨⟨by omega,ne,(F.bonds _ _ _).mpr (.back h),?_⟩,?_⟩
    · rw [Nat.add_sub_cancel]; exact trainedIDs F (.inr (.inl h))
    · rw [Nat.add_sub_cancel]; exact fun m => (m h.2).elim
  | trans _ _ a c => exact (a size).trans (c size)
  | symm _ ih =>
    apply Path.symm _ (ih size)
    rintro u v ⟨⟨l,d,g,a,c⟩,r⟩
    exact ⟨⟨l,d.symm,(F.bonds _ _ _).mpr (.symm ((F.bonds _ _ _).mp g)),c,a⟩,
      fun m => flip F (r (fun h => m (Or.symm h)))⟩
  | @keep i u v _ _ _ ih =>
    have p := ih (fun s a => size s (by omega))
    refine Path.keeps (P:=Path (Safe F (i+1)) u) ?_ p (.here _)
    exact fun e prev => prev.next (keep F small lt dense pos hp size fit e)

theorem lift (dense : F.toTrace.DenseCuts T pct) (hp : (100-pct)*(q-1) < 200)
    (fit : 3 ≤ T) (size : F.toTrace.Size q t) (e : Safe F t x y) : Path (F.linked t) x y := by
  obtain ⟨⟨l,xy,a,h⟩,r⟩ := e
  by_cases d : Stable F (t-T) t x y
  · exact .single (exactEdge F (by omega) l h d)
  obtain ⟨z,u,v,b,c,g,j⟩ := r d
  have p := other F dense hp (size t (by omega) x) a b xy u v d
  have w := other F dense hp (size t (by omega) y)
    ((F.bonds _ _ _).mpr (.symm ((F.bonds _ _ _).mp a))) c xy.symm v u (fun f => d (Or.symm f))
  have edge {i : I} (k : Learned F (t-1) i z) (m : Stable F (t-T) t i z) : F.linked t i z := by
    apply installed F k _ (by omega) (Nat.le_refl t)
    exact m.imp (fun f s a b => f s (by omega) b) (fun f s a b => f s (by omega) b)
  exact .next (.single (edge g p)) (F.transport.2.2.1 _ _ _ (edge j w)).2.2.2

theorem recovery (small : F.toTrace.SmallSurvive n) (lt : q < n)
    (dense : F.toTrace.DenseCuts T pct) (pos : 0 < pct) (hp : (100-pct)*(q-1) < 200)
    (fit : 3 ≤ T) (H : Nat) (size : ∀ i < H, F.toTrace.Size q i) : F.toTrace.Recovery 0 H := by
  have now {i : Nat} {u v : I} (hi : i < H) (b : F.bond i u v) : Path (F.linked i) u v := by
    have p := safePath F small lt dense pos hp fit ((F.bonds _ _ _).mp b) (size i hi)
    refine Path.keeps (P:=Path (F.linked i) u) ?_ p (.here _)
    exact fun e prev => prev.trans (lift F dense hp fit (size i hi) e)
  exact ⟨fun _ _ _ hi b _ => now hi b,fun i _ _ hi c => ⟨i,Nat.le_refl _,Nat.le_refl _,now hi (c i (Nat.le_refl _) (Nat.le_refl _))⟩⟩
end Mesh.Channel.Flood.Half
