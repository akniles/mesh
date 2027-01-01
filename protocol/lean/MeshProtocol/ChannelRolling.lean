import MeshProtocol.ChannelGrace

namespace Mesh.Channel.Flood
variable {I : Type} {Δ T : Nat} (F : Run (agent (I:=I)) Δ T)

theorem channelMemory {s : Nat} {u v : I} (ch : F.toTrace.ChannelAt T s u v) :
    (v,()) ∈ F.mem (s+1) u := by
  rw [(active F (F.transport.2.2.2.1 _ _ _ ch).2.1).1]
  exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨_,(F.external _ _ _ _).mpr ⟨ch,rfl⟩,List.mem_singleton_self _⟩))))

/-- The last safe start gives a linked tick, not necessarily the endpoint. -/
theorem recent {D : Nat} {u v : I} (safe : Δ ≤ D)
    (uv : (v,()) ∈ F.mem (D-Δ+1) u) (vu : (u,()) ∈ F.mem (D-Δ+1) v)
    (dir : F.toTrace.Direction (D-Δ) D u v ∨ F.toTrace.Direction (D-Δ) D v u) :
    ∃ d, D-Δ < d ∧ d ≤ D ∧ F.linked d u v := by
  rcases dir with a|a
  · obtain ⟨d,l,h,c,_⟩ := retry F uv (by omega) a
    exact ⟨d,l,by omega,installed F c⟩
  · obtain ⟨d,l,h,c,_⟩ := retry F vu (by omega) a
    exact ⟨d,l,by omega,(F.transport.2.2.1 _ _ _ (installed F c)).2.2.2⟩

namespace Pair
variable (Y : Run (agent (I:=Bool)) Δ T) {t : Nat} {x y : Bool}

theorem learned (b : Y.toTrace.Obl T t x y) (ne : x ≠ y) :
    T ≤ t ∧ (y,()) ∈ Y.mem (t-T+1) x ∧ (x,()) ∈ Y.mem (t-T+1) y := by
  induction b with
  | self => contradiction
  | @meet s u v h =>
    rw [Nat.add_sub_cancel]
    exact ⟨by omega, channelMemory Y ⟨s,by omega,by omega,.inl h⟩,
      channelMemory Y ⟨s,by omega,by omega,.inr h⟩⟩
  | @back s u v h =>
    obtain ⟨⟨p,e,l,_⟩,_⟩ := h
    rw [Nat.add_sub_cancel]
    exact ⟨by omega,remembered Y e (by omega),
      remembered Y (Y.transport.2.2.1 _ _ _ e).2.2.2 (by omega)⟩
  | keep _ _ _ ih =>
    obtain ⟨l,a,b⟩ := ih ne
    exact ⟨by omega,retain Y a (by omega),retain Y b (by omega)⟩
  | symm _ ih =>
    obtain ⟨l,a,b⟩ := ih ne.symm
    exact ⟨l,b,a⟩
  | @trans t u v w _ _ i j =>
    by_cases e : u = v
    · subst v; exact j ne
    have g : v = w := by cases u <;> cases v <;> cases w <;> simp_all
    subst w; exact i ne

theorem last {pct : Nat} (dense : Y.toTrace.DenseCuts T pct) (pos : 0 < pct)
    (safe : Δ ≤ T) (bond : Y.bond t x y) (ne : x ≠ y) :
    ∃ d, t-Δ < d ∧ d ≤ t ∧ Y.linked d x y := by
  obtain ⟨l,a,b⟩ := learned Y ((Y.bonds _ _ _).mp bond) ne
  have live := (Y.window bond ne t (by omega) (by omega)).1
  have self := (Y.bonds t x x).mpr (.self live)
  have cut := dense t x [x] [y] (by simp) (by simp) (by simp [ne]) (by
    intro z
    simp only [List.mem_singleton]
    have h : z = x ∨ z = y := by cases z <;> cases x <;> cases y <;> simp_all
    exact ⟨fun _ => h,fun g => g.elim (fun e => e.symm ▸ self) (fun e => e.symm ▸ bond)⟩)
  apply recent Y (by omega) (retain Y a (by omega)) (retain Y b (by omega))
  by_cases g : Y.toTrace.Direction (t-T) t x y ∨ Y.toTrace.Direction (t-T) t y x
  · exact g.imp (fun h k lo => h k (by omega)) (fun h k lo => h k (by omega))
  have bad := cut [(x,y)] (by simp) (by
    intro z hz; simp only [List.mem_singleton] at hz; subst z; exact ⟨by simp,by simp,g⟩)
  simp at bad
  omega
variable {pct R H : Nat}

theorem windows (dense : Y.toTrace.DenseCuts T pct) (pos : 0 < pct)
    (safe : Δ ≤ T) (room : Δ ≤ R+1) (S : Nat → Nat) :
    Y.toTrace.ShortWindows R H S (fun _ => 1) ∧
    ∀ s u v, Y.bond (s+R) u v → ∃ d, s ≤ d ∧ d ≤ s+R ∧ Path (Y.linked d) u v := by
  have step (s : Nat) (u v : Bool) (b : Y.bond (s+R) u v) :
      ∃ d, s ≤ d ∧ d ≤ s+R ∧ (u = v ∨ Y.linked d u v) := by
    by_cases e : u = v
    · exact ⟨s,by omega,by omega,.inl e⟩
    obtain ⟨d,l,h,a⟩ := last Y dense pos safe b e
    exact ⟨d,by omega,h,.inr a⟩
  constructor
  · intro n s u v _ _ c
    obtain ⟨d,l,h,a⟩ := step (s+S n) u v (c _ (by omega) (by omega))
    refine ⟨d,l,h,?_⟩
    rcases a with rfl|e
    · exact .here _ _
    · exact .next (.here 0 _) e
  · intro s u v b
    obtain ⟨d,l,h,a⟩ := step s u v b
    refine ⟨d,l,h,?_⟩
    rcases a with rfl|e
    · exact .here _
    · exact .next (.here _) e

/-- Separate experiment only: forbid charged breaks on the final Δ−1 transitions
    at onset, not during subsequent rolling repair. -/
theorem protectedOnset (dense : Y.toTrace.DenseCuts T pct) (pos : 0 < pct)
    (safe : Δ ≤ T) (room : Δ ≤ R+1) (S : Nat → Nat)
    (guard : ∀ t u v, t < H → Y.bond t u v → (t = 0 ∨ ¬ Y.bond (t-1) u v) →
      ∀ j, t-Δ < j → j < t → ¬ Y.Near j u (.broken v)) :
    Y.toTrace.Success R H S (fun _ => 1) := by
  obtain ⟨short,roll⟩ := windows (H:=H) Y dense pos safe room S
  refine ⟨⟨?_,fun s u v _ c => roll s u v (c _ (by omega) (by omega))⟩,short⟩
  intro t u v ht b fresh
  by_cases e : u = v
  · subst v; exact .here _
  obtain ⟨d,l,h,a⟩ := last Y dense pos safe b e
  apply Path.next (.here u)
  apply Classical.byContradiction
  intro miss
  obtain ⟨j,lo,hi,z,_⟩ := firstLoss Y a h (fun i il ih => Y.window b e i ih (by omega)) miss
  exact guard t u v ht b fresh j (by omega) hi z
end Pair
end Mesh.Channel.Flood
