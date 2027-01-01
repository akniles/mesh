import MeshProtocol.ChannelInstant
/-! Parent: instantaneous Flood recovery for protected classes with rounded singleton cuts. -/
namespace Mesh.Channel.Flood.Spine
variable {I : Type} {Δ T n q pct t : Nat} (F : Run (agent (I:=I)) Δ T) {x y : I}
def Step (i : Nat) (u v : I) := T ≤ i ∧ u ≠ v ∧ F.bond i u v ∧ Learned F (i-T) u v

theorem spine (small : F.toTrace.SmallSurvive n) (lt : q < n)
    (b : F.toTrace.Obl T t x y) (size : F.toTrace.Size q t) : Path (Step F t) x y := by
  induction b with
  | self => exact .here _
  | @meet s u v h =>
    by_cases ne : u = v
    · subst v; exact .here _
    refine .single ⟨by omega,ne,(F.bonds _ _ _).mpr (.meet h),?_⟩
    rw [Nat.add_sub_cancel]; exact trainedIDs F (.inl (.inl h))
  | @back s u v h =>
    by_cases ne : u = v
    · subst v; exact .here _
    refine .single ⟨by omega,ne,(F.bonds _ _ _).mpr (.back h),?_⟩
    rw [Nat.add_sub_cancel]; exact trainedIDs F (.inr (.inl h))
  | trans _ _ a c => exact (a size).trans (c size)
  | symm _ ih =>
    apply Path.symm _ (ih size)
    rintro u v ⟨l,d,g,a,c⟩
    exact ⟨l,d.symm,(F.bonds _ _ _).mpr (.symm ((F.bonds _ _ _).mp g)),c,a⟩
  | @keep i u v _ _ _ ih =>
    have p := ih (fun s a => size s (by omega))
    refine Path.keeps (P:=Path (Step F (i+1)) u) ?_ p (.here _)
    rintro a c ⟨l,d,g,h,j⟩ prev
    obtain ⟨o,w⟩ := small i a c g d ⟨q,lt,size i (by omega) c⟩
    exact prev.next ⟨by omega,d,(F.bonds _ _ _).mpr (.keep ((F.bonds _ _ _).mp g) o w),
      retain F h (by omega),retain F j (by omega)⟩

theorem enumerate {P : I → Prop} (cap : AtMost q P) :
    ∃ B : List I, B.Nodup ∧ (∀ i, i ∈ B ↔ P i) := by
  classical
  apply Classical.byContradiction
  intro miss
  have grow (m : Nat) : ∃ B : List I, B.Nodup ∧ (∀ i ∈ B, P i) ∧ B.length = m := by
    induction m with
    | zero => exact ⟨[],by simp⟩
    | succ m ih =>
      obtain ⟨B,h,a,l⟩ := ih
      have ex : ∃ i, P i ∧ i ∉ B := by
        apply Classical.byContradiction
        intro no
        exact miss ⟨B,h,fun i => ⟨a i,fun p => Classical.byContradiction fun e => no ⟨i,p,e⟩⟩⟩
      obtain ⟨i,p,e⟩ := ex
      exact ⟨i::B,List.nodup_cons.mpr ⟨e,h⟩,by
        intro j r; rcases List.mem_cons.mp r with rfl|b; exact p; exact a j b,by simp [l]⟩
  obtain ⟨B,h,a,l⟩ := grow (q+1)
  have := cap B h a
  omega

theorem rounded (dense : F.toTrace.DenseCuts T pct) (hp : (100-pct)*(q-1) < 100)
    (cap : AtMost q (F.bond t x)) (b : F.bond t x y) (ne : x ≠ y) : Stable F (t-T) t x y := by
  have self := (F.bonds t x x).mpr (.self (F.window b ne t (by omega) (by omega)).1)
  obtain ⟨B,nd,spec⟩ := enumerate (cap.mono (P:=fun i => i ≠ x ∧ F.bond t x i) (fun _ a => a.2))
  have lim : B.length ≤ q-1 := by
    have g := cap (x::B) (List.nodup_cons.mpr ⟨fun h => ((spec x).mp h).1 rfl,nd⟩)
      (by intro i h; rcases List.mem_cons.mp h with rfl|a; exact self; exact ((spec i).mp a).2)
    simp at g; omega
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

theorem recovery (G : Run (agent (I:=I)) 1 T) (small : G.toTrace.SmallSurvive n)
    (lt : q < n) (dense : G.toTrace.DenseCuts T pct) (hp : (100-pct)*(q-1) < 100)
    (l : 0 < T) (H : Nat) (size : ∀ i < H, G.toTrace.Size q i) : G.toTrace.Recovery 0 H := by
  have now {i : Nat} {u v : I} (hi : i < H) (b : G.bond i u v) : Path (G.linked i) u v := by
    have p := spine G small lt ((G.bonds _ _ _).mp b) (size i hi)
    refine Path.keeps (P:=Path (G.linked i) u) ?_ p (.here _)
    rintro a c ⟨h,d,g,m⟩ prev
    exact prev.next (exactEdge G l h m (rounded G dense hp (size i hi i (Nat.le_refl _) a) g d))
  exact ⟨fun _ _ _ hi b _ => now hi b,fun i _ _ hi c => ⟨i,(Nat.le_refl _),(Nat.le_refl _),now hi (c i (Nat.le_refl _) (Nat.le_refl _))⟩⟩
end Mesh.Channel.Flood.Spine
