import MeshProtocol.ChannelSample
import MeshProtocol.ChannelWindowTarget
/-! Parent: WindowRecovery via pair-specific corridors. -/
namespace Mesh.Channel.Flood.Corridor
variable {I : Type} {Δ T k s D b : Nat} (F : Run (agent (I:=I)) Δ T)

theorem slot (few : F.FewChanges k) (s W : Nat) (B : List I) (cap : B.length ≤ b)
    (room : (b*k+1)*W ≤ T) : ∃ d, s+W ≤ d ∧ d ≤ s+(b*k+1)*W ∧
      ∀ u ∈ B, ∀ j, d-W < j → j < d → ∀ c, ¬ F.Near j u c := by
  obtain ⟨J,l,g⟩ := Spine.unionTimes F few s B
  have bound := Nat.le_trans l (Nat.mul_le_mul_right k cap)
  apply Classical.byContradiction
  intro no
  have count (m : Nat) (hm : m ≤ b*k+1) : ∃ L : List Nat, L.Nodup ∧ L.length = m ∧
      ∀ j ∈ L, j ∈ J ∧ j < s+m*W := by
    induction m with
    | zero => exact ⟨[],by simp⟩
    | succ m ih =>
      obtain ⟨L,nd,len,ok⟩ := ih (by omega)
      have lim := Nat.mul_le_mul_right W hm
      rw [Nat.succ_mul m] at lim ⊢
      let d := s+(m*W+W)
      have ex : ∃ j ∈ J, d-W < j ∧ j < d := by
        apply Classical.byContradiction
        intro bad
        apply no
        refine ⟨d,by unfold d; omega,by unfold d; omega,?_⟩
        intro u a j x y c e
        exact bad ⟨j,g u a j (by unfold d at *; omega) (by unfold d at *; omega) c e,x,y⟩
      obtain ⟨j,a,e,f⟩ := ex
      unfold d at e f
      refine ⟨j::L,List.nodup_cons.mpr ⟨fun z => ?_,nd⟩,by simp [len],?_⟩
      · have := (ok j z).2; omega
      intro i r
      rcases List.mem_cons.mp r with rfl|p
      · exact ⟨a,f⟩
      obtain ⟨w,z⟩ := ok i p
      exact ⟨w,by omega⟩
  obtain ⟨L,nd,len,ok⟩ := count (b*k+1) (by omega)
  have := AtMost.of_list J L nd (fun i r => (ok i r).1)
  omega

theorem deliver {x y z : I} (a : ∀ i, s ≤ i → i ≤ s+Δ → F.linked i x z)
    (h : (y,()) ∈ F.mem (s+1) x) : (y,()) ∈ F.mem (s+Δ+1) z := by
  have start := a s (by omega) (by omega)
  let f : Frame I Unit := ⟨F.mem (s+1) x,[]⟩
  have send : .send z false f ∈ F.acts s x := by
    rw [(active F (F.transport.2.2.1 _ _ _ start).2.1).2]
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,(F.ordinary _ _ _ ()).mpr ⟨start,rfl⟩,List.mem_singleton_self _⟩))
  obtain ⟨i,g⟩ := List.mem_iff_getElem?.mp send
  obtain ⟨d,j,k⟩ := F.delivers _ _ _ _ _ _ g a
  obtain ⟨v,e,w,c,l,u,_,p⟩ := F.arrives _ _ _ _ _ k
  rw [g] at c
  cases c
  apply retain F (r:=d+1) _ (by omega)
  have link := a d (by omega) (by omega)
  rw [(active F (F.transport.2.2.1 _ _ _ link).2.2.1).1]
  exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨_,List.mem_iff_getElem?.mpr ⟨j,p⟩,h⟩))))

def Edge (s D : Nat) (B : List I) (u v : I) :=
  u ∈ B ∧ Learned F s u v ∧ Stable F s D u v

theorem corridor (few : F.FewChanges k) (B : List I) (cap : B.length ≤ b)
    (room : (b*k+1)*(Δ+Δ) ≤ T) (fit : s+(b*k+1)*(Δ+Δ) ≤ D) :
    ∃ r, s+Δ ≤ r ∧ r+Δ ≤ D ∧ ∀ u v, Edge F s D B u v →
      ∀ i, r ≤ i → i ≤ r+Δ → F.linked i u v := by
  obtain ⟨d,l,h,g⟩ := slot F few s _ B cap room
  refine ⟨d-Δ,by omega,by omega,?_⟩
  rintro u v ⟨m,a,e⟩ i lo hi
  apply Classical.byContradiction
  intro miss
  obtain ⟨j,x,y,c⟩ := spanLoss F a e (by omega) (by omega) miss
  exact g u m j (by omega) (by omega) _ c

theorem spread (few : F.FewChanges k) (room : (k+1)*(Δ+Δ) ≤ T)
    (fit : s+(k+1)*(Δ+Δ) ≤ D) {u v x : I} (a : Learned F s u v)
    (e : Stable F s D u v) (h : (x,()) ∈ F.mem (s+1) u) :
    (x,()) ∈ F.mem (D+1) v := by
  obtain ⟨r,l,z,g⟩ := corridor F few [u] (b:=1) (by simp) (by simpa) (by simpa using fit : s+(1*k+1)*(Δ+Δ) ≤ D)
  exact retain F (deliver F (g u v ⟨by simp,a,e⟩) (retain F h (by omega))) (by omega)

/-- Outstanding execution obligation, not a condition on the environment. -/
def Routes (b W H : Nat) := ∀ D u v, D < H → F.bond D u v → u ≠ v →
  ∃ B : List I, B.length ≤ b ∧ Path (Edge F (D-W) D B) u v

theorem windows {H W : Nat} (few : F.FewChanges k) (room : W ≤ T)
    (budget : (b*k+1)*(Δ+Δ) ≤ W) (routes : Routes F b W H) :
    F.toTrace.WindowRecovery T W H := by
  have last (t : Nat) (x y : I) (ht : t < H) (h : F.bond t x y) :
      ∃ r, t-W ≤ r ∧ r ≤ t ∧ Path (F.linked r) x y := by
    by_cases ne : x = y
    · subst y; exact ⟨t,by omega,by omega,.here _⟩
    obtain ⟨B,cap,p⟩ := routes t x y ht h ne
    have age : T ≤ t := by
      apply Nat.le_of_not_gt
      intro early
      have aux : ∀ i u v, F.toTrace.Obl T i u v → i < T → u = v := by
        intro i u v a
        induction a with
        | self => exact fun _ => rfl
        | symm _ ih => exact fun l => (ih l).symm
        | trans _ _ ih jh => exact fun l => (ih l).trans (jh l)
        | keep _ _ _ ih => exact fun l => ih (by omega)
        | meet | back => intro; omega
      exact ne (aux _ _ _ ((F.bonds _ _ _).mp h) early)
    obtain ⟨r,l,z,g⟩ := corridor F few B cap (Nat.le_trans budget room)
      (by omega : t-W+(b*k+1)*(Δ+Δ) ≤ t)
    exact ⟨r,by omega,by omega,Path.keeps (P:=fun u => Path (F.linked r) x u)
      (fun e prev => prev.next (g _ _ e r (by omega) (by omega))) p (.here _)⟩
  intro d u v hd h _
  obtain ⟨a,l,z,p⟩ := last d u v hd h
  refine ⟨a,by omega,z,p,?_⟩
  intro i lo hi cont
  obtain ⟨r,x,y,e⟩ := last (i+W) u v hi (cont _ (by omega) (by omega))
  exact ⟨r,by omega,y,e⟩
end Mesh.Channel.Flood.Corridor
