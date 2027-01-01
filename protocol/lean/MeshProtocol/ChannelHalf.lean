import MeshProtocol.ChannelSpine
import MeshProtocol.ChannelBypass
/-! Parent: replace an undialable fresh introduction by two installed hops at maturity. -/
namespace Mesh.Channel.Flood.Half
variable {I : Type} {T s t q pct : Nat} (F : Run (agent (I:=I)) 1 T) {x y z : I}

theorem ordinary (a : F.linked s x z) (b : F.linked (s+1) x z)
    (h : (y,()) ∈ F.mem (s+1) x) : (y,()) ∈ F.mem (s+1+1) z := by
  let f : Frame I Unit := ⟨F.mem (s+1) x,[]⟩
  have send : .send z false f ∈ F.acts s x := by
    rw [(active F (F.transport.2.2.1 _ _ _ a).2.1).2]
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,(F.ordinary _ _ _ ()).mpr ⟨a,rfl⟩,List.mem_singleton_self _⟩))
  obtain ⟨i,g⟩ := List.mem_iff_getElem?.mp send
  obtain ⟨d,j,k⟩ := F.delivers _ _ _ _ _ _ g (by
    intro r l u; rcases (show r = s ∨ r = s+1 by omega) with rfl|rfl; exact a; exact b)
  obtain ⟨v,e,w,c,l,u,_,p⟩ := F.arrives _ _ _ _ _ k
  rw [g] at c
  cases c
  have eq : d = s+1 := by omega
  subst d
  rw [(active F (F.transport.2.2.1 _ _ _ b).2.2.1).1]
  exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨_,List.mem_iff_getElem?.mpr ⟨j,p⟩,h⟩))))

theorem other (dense : F.toTrace.DenseCuts T pct) (hp : (100-pct)*(q-1) < 200)
    (cap : AtMost q (F.bond t x)) (a : F.bond t x y) (b : F.bond t x z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (miss : ¬ Stable F (t-T) t x y) :
    Stable F (t-T) t x z := by
  have self := (F.bonds t x x).mpr (.self (F.window a xy t (by omega) (by omega)).1)
  obtain ⟨B,nd,spec⟩ := Spine.enumerate (cap.mono (P:=fun i => i ≠ x ∧ F.bond t x i) (fun _ h => h.2))
  have lim : B.length ≤ q-1 := by
    have g := cap (x::B) (List.nodup_cons.mpr ⟨fun h => ((spec x).mp h).1 rfl,nd⟩)
      (by intro i h; rcases List.mem_cons.mp h with rfl|p; exact self; exact ((spec i).mp p).2)
    simp at g; omega
  have cut := dense t x [x] B (by simp) nd (by simp [spec]) (by
    intro i; simp only [List.mem_singleton,spec]; by_cases e : i = x
    · subst i; simp [self]
    simp [e])
  apply Classical.byContradiction
  intro no
  have g := cut [(x,y),(x,z)] (by simp [yz]) (by
    intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨by simp,(spec y).mpr ⟨xy.symm,a⟩,miss⟩
    · exact ⟨by simp,(spec z).mpr ⟨xz.symm,b⟩,no⟩)
  have := Nat.mul_le_mul_left (100-pct) lim
  simp at g; omega

theorem installed (h : Learned F s x z) (d : Stable F s t x z) {i : Nat}
    (lo : s+1 ≤ i) (hi : i ≤ t) : F.linked i x z := by
  obtain ⟨r,l,u,e⟩ := stableRecent F h d lo hi
  have : r = i := by omega
  exact this ▸ e

theorem fresh (dense : F.toTrace.DenseCuts T pct) (hp : (100-pct)*(q-1) < 200)
    (size : ∀ i, AtMost q (F.bond (s+T) i)) (fit : 3 ≤ T)
    (intro : F.Intro s x y) (b : F.bond (s+T) x z) (xz : x ≠ z) (yz : y ≠ z)
    (old : Learned F s x z) : Path (F.linked (s+T)) x y := by
  have xy := (F.channels s x y ⟨s,by omega,by omega,intro⟩).1
  have a : F.bond (s+T) x y := by
    apply (F.bonds _ _ _).mpr
    rcases intro with h|h; exact .meet h; exact .symm (.meet h)
  have h : Learned F s x y := trainedIDs F (.inl intro)
  by_cases d : Stable F s (s+T) x y
  · exact .single (installed F h d (by omega) (by omega))
  have m : ¬ Stable F (s+T-T) (s+T) x y := by simpa using d
  have u := other F dense hp (size x) a b xy xz yz m
  have v := other F dense hp (size y) ((F.bonds _ _ _).mpr (.symm ((F.bonds _ _ _).mp a)))
    ((F.bonds _ _ _).mpr (.trans (.symm ((F.bonds _ _ _).mp a)) ((F.bonds _ _ _).mp b)))
    xy.symm yz xz (fun g => m (Or.symm g))
  rw [Nat.add_sub_cancel] at u v
  have e : ∀ i, s+1 ≤ i → i ≤ s+T → F.linked i x z := fun _ => installed F old u
  have f := ordinary F (e (s+1) (by omega) (by omega)) (e (s+2) (by omega) (by omega))
    (retain F h.1 (by omega))
  have g := forwardIntro F intro (by omega) old.1
  have w : Learned F (s+2) y z := ⟨retain F g (by omega),f⟩
  have dir : Stable F (s+2) (s+T) y z := Or.imp (fun j i l r => j i (by omega) r)
    (fun j i l r => j i (by omega) r) v
  exact .next (.single (e _ (by omega) (by omega)))
    (F.transport.2.2.1 _ _ _ (installed F w dir (by omega) (by omega))).2.2.2
end Mesh.Channel.Flood.Half
