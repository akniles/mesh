import MeshProtocol.Repair

namespace Mesh.Flood
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {Δ : Nat} (E : Execution (proto Id) Δ)

/-- Even a single direction of prior knowledge suffices. -/
def Blind (d : Nat) (x y : Id) := y ∉ E.memory (d-Δ+1) x ∧ x ∉ E.memory (d-Δ+1) y

omit [Fintype Id] [DecidableEq Id] in
private theorem area (A B : List Id) : (A ×ˢ B).length = A.length * B.length := by
  induction A with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    change (B.map (Prod.mk x) ++ (xs ×ˢ B)).length = _
    simp [ih,Nat.succ_mul,Nat.add_comm]

/-- A disconnected class forces a large set of missing knowledge (counting
only continuously allowed pairs). No restriction on old classes or departures. -/
theorem obstruction {T pct d : Nat} {u v : Id} (dense : E.DenseCuts T pct)
    (delay : Δ ≤ T) (age : Δ ≤ d) (b : E.Bonded T d u v)
    (no : ¬ Path (Internal E T d) u v) :
    ∃ A B : List Id, A.Nodup ∧ B.Nodup ∧ u ∈ A ∧ v ∈ B ∧ (∀ x ∈ A, x ∉ B) ∧
      (∀ x, E.network T d u x ↔ x ∈ A ∨ x ∈ B) ∧
      ∃ L : List (Id × Id), L.Nodup ∧
        A.length * B.length ≤ L.length + (100-pct)*(A.length*B.length)/100 ∧
        ∀ p ∈ L, p.1 ∈ A ∧ p.2 ∈ B ∧ Blind E d p.1 p.2 ∧
          ∀ r, d-T ≤ r → r ≤ d → E.allowed r p.1 p.2 := by
  classical
  let C := Path (Internal E T d) u
  let all := (Finset.univ : Finset Id).toList
  let A := all.filter fun x => decide (E.network T d u x ∧ C x)
  let B := all.filter fun x => decide (E.network T d u x ∧ ¬ C x)
  have ma (x) : x ∈ A ↔ E.network T d u x ∧ C x := by simp [A,all]
  have mb (x) : x ∈ B ↔ E.network T d u x ∧ ¬ C x := by simp [B,all]
  have na : A.Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
  have nb : B.Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
  have dis : ∀ x ∈ A, x ∉ B := fun x a z => ((mb x).mp z).2 ((ma x).mp a).2
  have cover : ∀ x, E.network T d u x ↔ x ∈ A ∨ x ∈ B := by
    intro x; rw [ma,mb]; tauto
  let bad := fun p : Id × Id => decide (¬ ∀ r, d-T ≤ r → r ≤ d → E.allowed r p.1 p.2)
  have mem (p : Id × Id) (hp : p ∈ A ×ˢ B) : p.1 ∈ A ∧ p.2 ∈ B := by
    change p ∈ A.flatMap (fun x => B.map (Prod.mk x)) at hp
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact ⟨hx,hy⟩
  have bound := dense d u A B na nb dis cover ((A ×ˢ B).filter bad)
    ((na.product nb).filter _) (by
      intro p hp
      obtain ⟨h,z⟩ := List.mem_filter.mp hp
      exact ⟨(mem p h).1,(mem p h).2,of_decide_eq_true z⟩)
  refine ⟨A,B,na,nb,(ma u).mpr ⟨.self b.onlineLeft,.here _⟩,(mb v).mpr ⟨b,no⟩,
    dis,cover,_,(na.product nb).filter (!bad ·),?_,?_⟩
  · have eq := filter_split bad (A ×ˢ B)
    rw [area] at eq
    exact eq.le.trans ((Nat.add_comm _ _).le.trans (Nat.add_le_add_left bound _))
  intro p hp
  obtain ⟨h,z⟩ := List.mem_filter.mp hp
  simp [bad] at z
  obtain ⟨a,c⟩ := mem p h
  obtain ⟨ax,cx⟩ := (ma _).mp a
  obtain ⟨ay,cy⟩ := (mb _).mp c
  have un : ¬ E.linked d p.1 p.2 := fun l => cy (cx.next ⟨ax.symm.trans ay,l⟩)
  refine ⟨a,c,⟨fun m => un (dialStored E m (by omega) ?_),
    fun m => un (flipLink E (dialStored E m (by omega) ?_))⟩,fun r lo hi => z r (by omega) hi⟩
  · exact fun r lo hi => z r (by omega) hi
  · exact fun r lo hi => E.allowed_symm (z r (by omega) hi)

/-- A historical open may predate the current online intervals. -/
def Seed (s T : Nat) (x y : Id) :=
  (E.contact s x y ∨ E.contact s y x ∨ ∃ r < s, E.linked r x y) ∧
  ∀ t, s ≤ t → t ≤ s+T → E.allowed t x y

theorem seeded {s T t : Nat} {x y : Id} (h : Seed E s T x y)
    (lo : s+Δ ≤ t) (hi : t ≤ s+T) : E.linked t x y := by
  have learn {a b : Id} (c : E.contact s a b) (on : E.online s a) : b ∈ E.memory (s+1) a := by
    have f := congrArg Prod.fst (E.runs on)
    dsimp only [proto] at f
    rw [f]
    exact List.mem_dedup.mpr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,(E.told_contact _ _ _).mpr ⟨on,c⟩,by simp [Flood.learn]⟩)))
  obtain ⟨c,a⟩ := h
  have av := a s le_rfl (by omega)
  rcases c with c | c | ⟨r,l,p⟩
  · exact dialStored E (learn c (E.allowed_online av).1) lo (fun i j k => a i j (k.trans hi))
  · exact flipLink E (dialStored E (learn c (E.allowed_online (E.allowed_symm av)).1) lo
      (fun i j k => E.allowed_symm (a i j (k.trans hi))))
  exact dialStored E (storedLater E (linkedStored E (flipLink E p)).2 l.le) lo
    (fun i j k => a i j (k.trans hi))

theorem chain {s T n : Nat} {x y : Id} (p : Within (Seed E s T) n x y)
    (time : n*Δ ≤ T) : x = y ∨ x ∈ E.memory (s+n*Δ+1) y := by
  induction p with
  | here => exact .inl rfl
  | @next j x u v _ e ih =>
    rw [Nat.succ_mul] at time ⊢
    right
    rcases ih (by omega) with eq | m
    · subst u; exact (linkedStored E (seeded E e (by omega) (by omega))).2
    by_cases z : j = 0
    · subst j
      simp only [Nat.zero_mul,Nat.zero_add] at *
      rename_i p
      cases p
      exact (linkedStored E (seeded E e le_rfl (by omega))).2
    have lb : Δ ≤ j*Δ := by simpa using Nat.mul_le_mul_right Δ (show 1 ≤ j by omega)
    rw [← Nat.add_assoc s]
    exact relay E m (fun r l h => seeded E e (by omega) (by omega))

private theorem ageBound {T t : Nat} {x y : Id} (b : E.Bonded T t x y) : x = y ∨ T ≤ t := by
  induction b with
  | self _ => exact .inl rfl
  | contact | back => right; omega
  | keep _ _ _ ih => exact ih.imp_right (by omega)
  | symm _ ih => exact ih.imp_left Eq.symm
  | trans _ _ i j => exact i.elim (fun h => j.imp_left h.trans) Or.inr

theorem failureExposure {k T n₀ a f pct H : Nat} {W : Nat → Nat}
    (adm : E.Admissible k T n₀ a f pct W) (delay : Δ ≤ T) (fail : ¬ E.KeepsBonds T H) :
    ∃ d < H, ∃ u, ∃ A B : List Id, A.Nodup ∧ B.Nodup ∧ A ≠ [] ∧ B ≠ [] ∧
      (∀ x ∈ A, x ∉ B) ∧ (∀ x, E.network T d u x ↔ x ∈ A ∨ x ∈ B) ∧
      ∃ L : List (Id × Id), L.Nodup ∧
        A.length * B.length ≤ L.length + (100-pct)*(A.length*B.length)/100 ∧
        ∀ p ∈ L, p.1 ∈ A ∧ p.2 ∈ B ∧ Blind E d p.1 p.2 ∧
          (∀ r, d-T ≤ r → r ≤ d → E.allowed r p.1 p.2) ∧
          ∀ s w n, n*Δ ≤ w → s+n*Δ+Δ ≤ d → ¬ Within (Seed E s w) n p.1 p.2 := by
  unfold KeepsBonds at fail
  push Not at fail
  obtain ⟨d,u,v,lt,b,no⟩ := fail
  have age := (ageBound E b).resolve_left (fun h => no (h ▸ Path.here _))
  have bad : ¬ Path (Internal E T d) u v := by
    apply mt _ no
    intro p
    clear no b
    induction p with
    | here => exact .here _
    | next _ e ih => exact ih.next e.2
  obtain ⟨A,B,na,nb,ha,hb,dis,cov,L,nd,size,h⟩ := obstruction E adm.2.2.2.1 delay
    (delay.trans age) b bad
  refine ⟨d,lt,u,A,B,na,nb,List.ne_nil_of_mem ha,List.ne_nil_of_mem hb,dis,cov,L,nd,size,?_⟩
  intro p hp
  obtain ⟨ax,by',blind,av⟩ := h p hp
  refine ⟨ax,by',blind,av,?_⟩
  intro s w n lw time path
  rcases chain E path lw with eq | m
  · exact dis _ ax (eq.symm ▸ by')
  exact blind.2 (storedLater E m (by omega))

end Mesh.Flood
