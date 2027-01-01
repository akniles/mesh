import MeshProtocol.ChannelSpan
namespace Mesh.Channel.Flood.Triple
variable {Δ T k n pct : Nat} (F : Run (agent (I:=Fin 3)) Δ T)
variable {x y : Fin 3} {t : Nat}

theorem cap (v : Fin 3) : AtMost 3 (F.bond t v) := by
  refine (AtMost.of_list [(0 : Fin 3),1,2]).mono ?_
  intro i _
  simp; omega

theorem neighbor (small : F.toTrace.SmallSurvive n) (hn : 3 < n)
    (b : F.toTrace.Obl T t x y) (ne : x ≠ y) :
    T ≤ t ∧ ∃ z, x ≠ z ∧ F.bond t x z ∧ Learned F (t-T) x z := by
  have both : (T ≤ t ∧ ∃ z, x ≠ z ∧ F.bond t x z ∧ Learned F (t-T) x z) ∧
      (T ≤ t ∧ ∃ z, y ≠ z ∧ F.bond t y z ∧ Learned F (t-T) y z) := by
    have carry {i : Nat} {u : Fin 3} (h : T ≤ i ∧ ∃ z, u ≠ z ∧ F.bond i u z ∧ Learned F (i-T) u z) :
        T ≤ i+1 ∧ ∃ z, u ≠ z ∧ F.bond (i+1) u z ∧ Learned F (i+1-T) u z := by
      obtain ⟨l,z,d,g,a,c⟩ := h
      obtain ⟨p,q⟩ := small i u z g d ⟨3,hn,cap F z⟩
      exact ⟨by omega,z,d,(F.bonds _ _ _).mpr (.keep ((F.bonds _ _ _).mp g) p q),
        retain F a (by omega),retain F c (by omega)⟩
    induction b with
    | self => contradiction
    | @meet s u v h =>
      have a := trainedIDs F (s:=s) (u:=u) (v:=v) (.inl (.inl h))
      rw [Nat.add_sub_cancel]
      exact ⟨⟨by omega,v,ne,(F.bonds _ _ _).mpr (.meet h),a⟩,
        by omega,u,ne.symm,(F.bonds _ _ _).mpr (.symm (.meet h)),a.symm⟩
    | @back s u v h =>
      have a := trainedIDs F (s:=s) (u:=u) (v:=v) (.inr (.inl h))
      rw [Nat.add_sub_cancel]
      exact ⟨⟨by omega,v,ne,(F.bonds _ _ _).mpr (.back h),a⟩,
        by omega,u,ne.symm,(F.bonds _ _ _).mpr (.symm (.back h)),a.symm⟩
    | keep _ _ _ ih => exact ⟨carry (ih ne).1,carry (ih ne).2⟩
    | symm _ ih => exact (ih ne.symm).symm
    | @trans i u v w _ _ a c =>
      by_cases e : u = v
      · subst v; exact c ne
      by_cases g : v = w
      · subst w; exact a ne
      exact ⟨(a e).1,(c g).2⟩
  exact both.1

theorem stable (dense : F.toTrace.DenseCuts T pct) (hp : 50 < pct)
    (b : F.bond t x y) (ne : x ≠ y) : Stable F (t-T) t x y := by
  have self := (F.bonds t x x).mpr (.self (F.window b ne t (by omega) (by omega)).1)
  classical
  let B := [(0 : Fin 3),1,2].filter (fun i => decide (i ≠ x) && decide (F.bond t x i))
  have spec (i : Fin 3) : i ∈ B ↔ i ≠ x ∧ F.bond t x i := by
    have all : i ∈ [(0 : Fin 3),1,2] := by simp; omega
    simp [B,all]
  have nd : B.Nodup := List.Pairwise.filter _ (by decide)
  have lim : B.length ≤ 2 := by
    have g := cap F (t:=t) x (x::B) (List.nodup_cons.mpr ⟨fun h => (spec x |>.mp h).1 rfl,nd⟩)
      (by intro i h; rcases List.mem_cons.mp h with rfl|a; exact self; exact ((spec i).mp a).2)
    simpa using g
  have cut := dense t x [x] B (by simp) nd (by simp [spec]) (by
    intro i; simp only [List.mem_singleton,spec]; by_cases e : i = x
    · subst i; simp [self]
    simp [e])
  apply Classical.byContradiction
  intro miss
  have g := cut [(x,y)] (by simp) (by
    intro p h; simp only [List.mem_singleton] at h; subst p
    exact ⟨by simp,(spec y).mpr ⟨ne.symm,b⟩,miss⟩)
  have h := Nat.mul_le_mul_left (100-pct) lim
  simp at g; omega
theorem last (small : F.toTrace.SmallSurvive n) (hn : 3 < n)
    (dense : F.toTrace.DenseCuts T pct) (hp : 50 < pct)
    (few : F.FewChanges k) (room : (k+1)*Δ ≤ T) (b : F.bond t x y) :
    ∃ d, t ≤ d+(k+1)*Δ ∧ d ≤ t ∧ Path (F.linked d) x y ∧ Execution.Within (F.linked d) 2 x y := by
  by_cases ne : x = y
  · subst y; exact ⟨t,by omega,by omega,.here _,.here _ _⟩
  have obl := (F.bonds _ _ _).mp b
  obtain ⟨l,z,xz,bz,hz⟩ := neighbor F small hn obl ne
  obtain ⟨_,w,yw,bw,hw⟩ := neighbor F small hn (.symm obl) (Ne.symm ne)
  have advance {u v : Fin 3} (a : Learned F (t-T) u v) : Learned F (t-(k+1)*Δ) u v :=
    ⟨retain F a.1 (by omega),retain F a.2 (by omega)⟩
  have direct (a : Learned F (t-T) x y) : ∃ d, t ≤ d+(k+1)*Δ ∧ d ≤ t ∧
      Path (F.linked d) x y ∧ Execution.Within (F.linked d) 2 x y := by
    have bound : Δ ≤ (k+1)*Δ := by rw [Nat.succ_mul]; omega
    obtain ⟨d,i,j,e⟩ := stableRecent F a (stable F dense hp b ne) (t:=t) (by omega) (by omega)
    exact ⟨d,by omega,j,.next (.here _) e,.next (.here 1 _) e⟩
  by_cases a : z = y
  · subst z; exact direct hz
  by_cases c : w = x
  · subst w; exact direct ⟨hw.2,hw.1⟩
  have eq : z = w := by omega
  subst w
  have rev {u v : Fin 3} (g : F.bond t u v) (d : u ≠ v) : Stable F (t-(k+1)*Δ) t v u := by
    rcases stable F dense hp g d with e|e
    · exact .inr (fun i lo hi => e i (by omega) hi)
    exact .inl (fun i lo hi => e i (by omega) hi)
  obtain ⟨d,lo,hi,edges⟩ := simultaneous F few room (s:=t-(k+1)*Δ) (D:=t) (by omega)
    z (fun i => i = x ∨ i = y) (by
      rintro i (rfl|rfl)
      · exact advance ⟨hz.2,hz.1⟩
      exact advance ⟨hw.2,hw.1⟩) (by
      rintro i (rfl|rfl)
      · exact rev bz xz
      exact rev bw yw)
  have e := (F.transport.2.2.1 _ _ _ (edges x (.inl rfl))).2.2.2
  have f := edges y (.inr rfl)
  exact ⟨d,by omega,by omega,.next (.next (.here _) e) f,.next (.next (.here 0 _) e) f⟩
end Mesh.Channel.Flood.Triple
