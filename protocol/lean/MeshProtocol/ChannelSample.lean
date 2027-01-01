import MeshProtocol.ChannelSpine
/-! Parent: one common installed tick for a protected class, without combining independent good ticks. -/
namespace Mesh.Channel.Flood.Spine
variable {I : Type} {Δ T n q pct t k : Nat} (F : Run (agent (I:=I)) Δ T)

theorem unionTimes (few : F.FewChanges k) (s : Nat) (B : List I) :
    ∃ J : List Nat, J.length ≤ B.length*k ∧ ∀ u ∈ B, ∀ j, s ≤ j → j < s+T →
      ∀ c, F.Near j u c → j ∈ J := by
  induction B with
  | nil => exact ⟨[],by simp⟩
  | cons u B ih =>
    obtain ⟨J,l,a⟩ := ih
    obtain ⟨L,nd,h⟩ := enumerate (few s u)
    have cap := few s u L nd (fun p e => (h p).mp e)
    refine ⟨L.map Prod.fst ++ J,by simp [Nat.succ_mul]; omega,?_⟩
    intro v hv j lo hi c e
    rcases List.mem_cons.mp hv with rfl|b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨(j,c),(h _).mpr ⟨lo,hi,e⟩,rfl⟩)
    exact List.mem_append_right _ (a v b j lo hi c e)

theorem common (small : F.toTrace.SmallSurvive n) (lt : q < n)
    (dense : F.toTrace.DenseCuts T pct) (hp : (100-pct)*(q-1) < 100)
    (few : F.FewChanges k) (room : (q*k+1)*Δ ≤ T) (size : F.toTrace.Size q t)
    (x : I) (ht : T ≤ t) : ∃ d, t ≤ d+(q*k+1)*Δ ∧ d ≤ t ∧
      ∀ y, F.bond t x y → Path (F.linked d) x y := by
  let s := t-(q*k+1)*Δ
  obtain ⟨B,h,a⟩ := enumerate (size t (Nat.le_refl _) x)
  have cap := size t (Nat.le_refl _) x B h (fun u b => (a u).mp b)
  obtain ⟨J,l,g⟩ := unionTimes F few s B
  have bound := Nat.le_trans l (Nat.mul_le_mul_right k cap)
  have slot : ∃ d, s+Δ ≤ d ∧ d ≤ t ∧ ∀ j ∈ J, d-Δ < j → d ≤ j := by
    apply Classical.byContradiction
    intro no
    have count (m : Nat) (hm : m ≤ q*k+1) : ∃ L : List Nat, L.Nodup ∧ L.length = m ∧
        ∀ j ∈ L, j ∈ J ∧ j < s+m*Δ := by
      induction m with
      | zero => exact ⟨[],by simp⟩
      | succ m ih =>
        obtain ⟨L,nd,len,ok⟩ := ih (by omega)
        have lim := Nat.mul_le_mul_right Δ hm
        rw [Nat.succ_mul m] at lim ⊢
        let d := s+(m*Δ+Δ)
        have hi : d ≤ t := by unfold d s; omega
        have ex : ∃ j ∈ J, d-Δ < j ∧ j < d := by
          apply Classical.byContradiction
          intro bad
          exact no ⟨d,by unfold d; omega,hi,fun j b e => Nat.le_of_not_gt fun f => bad ⟨j,b,e,f⟩⟩
        obtain ⟨j,b,e,f⟩ := ex
        unfold d at e f
        refine ⟨j::L,List.nodup_cons.mpr ⟨fun z => ?_,nd⟩,by simp [len],?_⟩
        · have := (ok j z).2; omega
        intro i r
        rcases List.mem_cons.mp r with rfl|p
        · exact ⟨b,f⟩
        obtain ⟨w,z⟩ := ok i p
        exact ⟨w,by omega⟩
    obtain ⟨L,nd,len,ok⟩ := count (q*k+1) (by omega)
    have := AtMost.of_list J L nd (fun i r => (ok i r).1)
    omega
  obtain ⟨d,lo,hi,free⟩ := slot
  unfold s at lo
  refine ⟨d,by omega,hi,?_⟩
  intro y b
  have p := spine F small lt ((F.bonds _ _ _).mp b) size
  refine (Path.keeps (P:=fun u => (x = u ∨ F.bond t x u) ∧ Path (F.linked d) x u) ?_ p
    ⟨.inl rfl,.here _⟩).2
  rintro u v ⟨_,ne,buv,m⟩ ⟨xu,prev⟩
  have bx : F.bond t x u := by
    rcases xu with rfl|w
    · exact (F.bonds _ _ _).mpr (.self (F.window buv ne t (by omega) (by omega)).1)
    exact w
  refine ⟨.inr ((F.bonds _ _ _).mpr (.trans ((F.bonds _ _ _).mp bx) ((F.bonds _ _ _).mp buv))),prev.next ?_⟩
  apply Classical.byContradiction
  intro miss
  obtain ⟨j,e,f,c⟩ := spanLoss F m (rounded F dense hp (size t (Nat.le_refl _) u) buv ne) (by omega) hi miss
  have mem := g u ((a u).mpr bx) j (by unfold s; omega) (by unfold s; omega) _ c
  exact Nat.not_le_of_lt f (free j mem e)

/-- Four-member cap: at 67 percent singleton cuts round to zero missing pairs. -/
theorem four (G : Run (agent (I:=I)) Δ ((4*k+1)*Δ))
    (small : G.toTrace.SmallSurvive 5) (dense : G.toTrace.DenseCuts ((4*k+1)*Δ) 67)
    (few : G.FewChanges k) (s : Nat) (size : G.toTrace.Size 4 (s+(4*k+1)*Δ)) (x : I) :
    ∃ d, s ≤ d ∧ d ≤ s+(4*k+1)*Δ ∧ ∀ y, G.bond (s+(4*k+1)*Δ) x y → Path (G.linked d) x y := by
  obtain ⟨d,l,h,p⟩ := common G small (q:=4) (by decide) dense (by decide) few
    (Nat.le_refl _) size x (by omega)
  exact ⟨d,by omega,h,p⟩
end Mesh.Channel.Flood.Spine
