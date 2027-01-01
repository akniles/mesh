import MeshProtocol.BondFacts

/-! A schedule independent of protocol choices. Two chains introduced at tick 1,
one cross introduction at 1+T, all pairs allowed at the deadline, then only the original
bridge forbidden. Opening requires availability two ticks earlier.
No claim that an arbitrary Protocol admits executions: that is a separate obligation. -/
namespace Mesh.Cut
open Execution
abbrev Node (n : Nat) := Bool × Fin n
variable {n T : Nat} {Msg Mem : Type} {P : Protocol (Node n) Msg Mem} {Δ : Nat}
variable {E : Execution P Δ}

def side (b : Bool) (n : Nat) := (List.finRange n).map (Prod.mk b)
theorem member {b : Bool} {v : Node n} : v ∈ side b n ↔ v.1 = b := by
  obtain ⟨c,i⟩ := v
  simp [side, List.mem_finRange, eq_comm]

def nodes (n : Nat) := side false n ++ side true n

theorem distinct : (nodes n).Nodup := by
  have h (b : Bool) : (side b n).Nodup :=
    List.Pairwise.map (Prod.mk b) (fun _ _ ne eq => ne (congrArg Prod.snd eq)) (List.nodup_finRange n)
  refine List.nodup_append.mpr ⟨h _, h _, ?_⟩
  intro x hx y hy eq
  subst y
  exact Bool.false_ne_true ((member.mp hx).symm.trans (member.mp hy))

theorem all_nodes (v : Node n) : v ∈ nodes n := by
  simp only [nodes, List.mem_append, member]
  cases v.1 <;> simp

structure Schedule (E : Execution P Δ) (T : Nat) : Prop where
  setup : ∀ t u v, E.opened t u v → ∃ s, s + 2 = t ∧ E.allowed s u v
  online : ∀ t v, E.online t v ↔ 1 ≤ t
  allowed : ∀ t u v, E.allowed t u v ↔ 1 ≤ t ∧ u ≠ v ∧
    (u.1 = v.1 ∨ (t ≤ 1 + T + T ∧ u.2.val = 0 ∧ v.2.val = 0) ∨
      (1 + T + T ≤ t ∧ ¬ (u.2.val = 0 ∧ v.2.val = 0)))
  contact : ∀ t u v, E.contact t u v ↔
    (t = 1 ∧ u.1 = v.1 ∧ u.2.val + 1 = v.2.val) ∨
    (t = 1 + T ∧ u.1 = false ∧ v.1 = true ∧ u.2.val = 0 ∧ v.2.val = 0)

namespace Schedule
variable (h : Schedule E T)
include h

omit h in
theorem link {t : Nat} {x y : Node n} (e : E.linked t x y) : E.allowed t x y := by
  cases t with
  | zero => exact (E.no_links _ _ e).elim
  | succ t => exact ((E.link_next t x y).mp e).1

theorem persist {s t : Nat} {u v : Node n} (base : E.Bonded T s u v) (late : s ≤ t) : E.Bonded T t u v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le late
  clear late
  induction k with
  | zero => exact base
  | succ k ih => exact .keep ih ((h.online _ _).mpr (by omega)) ((h.online _ _).mpr (by omega))

theorem same {t : Nat} (late : 1 + T ≤ t) (u v : Node n) (eq : u.1 = v.1) :
    E.Bonded T t u v := by
  have chain (b : Bool) (i : Fin n) : E.Bonded T t (b, ⟨0, by have := i.isLt; omega⟩) (b,i) := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => exact .self ((h.online _ _).mpr (by omega))
    | succ i ih =>
      apply Bonded.trans (ih (by omega))
      have base : E.Bonded T (1+T) (b, ⟨i, by omega⟩) (b, ⟨i+1,hi⟩) := by
        refine .contact ((h.contact _ _ _).mpr (Or.inl ⟨rfl,rfl,rfl⟩)) ?_
        intro r hr _
        exact (h.allowed _ _ _).mpr ⟨hr, fun e => by have a := congrArg (fun x : Node n => x.2.val) e; simp at a, Or.inl rfl⟩
      exact h.persist base late
  obtain ⟨b,i⟩ := u
  obtain ⟨c,j⟩ := v
  change b = c at eq
  subst c
  exact .trans (.symm (chain b i)) (chain b j)

theorem merged {t : Nat} (late : 1+T+T ≤ t) (u v : Node n) : E.Bonded T t u v := by
  let i : Fin n := ⟨0, by have := u.2.isLt; omega⟩
  have cross : E.Bonded T t (false,i) (true,i) := by
    refine h.persist (s := 1+T+T) ?_ late
    refine .contact ((h.contact _ _ _).mpr (Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩)) ?_
    intro r hr hr'
    exact (h.allowed _ _ _).mpr ⟨by omega, by simp, Or.inr (.inl ⟨hr',rfl,rfl⟩)⟩
  apply Bonded.trans (h.same (by omega) u (u.1,i) rfl)
  refine .trans ?_ (h.same (by omega) (v.1,i) v rfl)
  cases u.1 <;> cases v.1
  · exact .self ((h.online _ _).mpr (by omega))
  · exact cross
  · exact .symm cross
  · exact .self ((h.online _ _).mpr (by omega))

theorem failed (big : 51 ≤ n) : ¬ E.KeepsBonds T (3+T+T) := by
  intro ok
  let i : Fin n := ⟨0, by omega⟩
  have p := ok (2+T+T) (false,i) (true,i) (by omega) (h.merged (by omega) _ _)
  have bad : (true,i).1 = false := Path.keeps (P := fun x => x.1 = false) (by
    intro x y e hx
    apply Classical.byContradiction; intro hy
    have diff : x.1 ≠ y.1 := fun eq => hy (eq.symm.trans hx)
    rw [show 2+T+T = 1+T+T+1 by omega] at e
    obtain ⟨a,prior,_⟩ := (E.link_next _ _ _).mp e
    have other := (((h.allowed _ _ _).mp a).2.2.resolve_left diff).resolve_left (by omega)
    have early (s : Nat) (lt : s < 1+T+T) (hs : E.allowed s x y) : False :=
      other.2 ((((h.allowed _ _ _).mp hs).2.2.resolve_left diff).resolve_right (by omega)).2
    rcases prior with old | fresh
    · cases d : 1+T+T with
      | zero => omega
      | succ r =>
        rw [d] at old
        rcases ((E.link_next _ _ _).mp old).2.1 with before | op
        · exact early r (by omega) (link before)
        · obtain ⟨s,_,hs⟩ := h.setup _ _ _ op
          exact early s (by omega) hs
    · obtain ⟨s,_,hs⟩ := h.setup _ _ _ fresh
      exact early s (by omega) hs) p rfl
  cases bad

theorem few : E.FewChanges 5 T := by
  intro t v
  let atIdx (i : Nat) : Node n := (v.1, if hi : i < n then ⟨i,hi⟩ else v.2)
  have idx (u : Node n) (i : Nat) (he : u.1 = v.1) (hi : u.2.val = i) : u = atIdx i := by
    subst i
    simp [atIdx, u.2.isLt]
    exact Prod.ext he rfl
  let opposite : Node n := (!v.1,v.2)
  have opp (u : Node n) (ne : v.1 ≠ u.1) (eq : v.2 = u.2) : u = opposite := by
    refine Prod.ext ?_ ?_
    · change u.1 = !v.1
      cases a : v.1 <;> cases b : u.1 <;> simp_all
    · exact eq.symm
  refine (AtMost.of_list ([(0, Change.on v), (1, .contact (atIdx (v.2.val+1))),
    (1, .contact (atIdx (v.2.val-1))), (1+T, .contact opposite),
    (1+T+T, .broken opposite)] : List (Nat × Change (Node n)))).mono ?_
  rintro ⟨s,c⟩ ⟨_,_,hn⟩
  change E.Near s v c at hn
  cases c with
  | off u => exact (hn.2.1 ((h.online _ _).mpr (by omega))).elim
  | on u =>
    obtain ⟨h0,_,he⟩ := hn
    have hs : s = 0 := by rw [h.online] at h0; omega
    subst s
    rcases he with rfl | ⟨r,hr,e,_⟩
    · simp
    · have := ((h.allowed _ _ _).mp (link e)).1; omega
  | broken u =>
    obtain ⟨e,_,_,no⟩ := hn
    obtain ⟨_,ne,he⟩ := (h.allowed _ _ _).mp (link e)
    have diff : v.1 ≠ u.1 := fun eq => no ((h.allowed _ _ _).mpr ⟨by omega,ne,.inl eq⟩)
    rcases he.resolve_left diff with ⟨le,a,b⟩ | ⟨le,other⟩
    · have gt : ¬ s+1 ≤ 1+T+T := fun l => no ((h.allowed _ _ _).mpr ⟨by omega,ne,.inr (.inl ⟨l,a,b⟩)⟩)
      have hs : s = 1+T+T := by omega
      simp [hs, opp u diff (Fin.ext (a.trans b.symm))]
    · exact (no ((h.allowed _ _ _).mpr ⟨by omega,ne,.inr (.inr ⟨by omega,other⟩)⟩)).elim
  | contact u =>
    change E.contact s v u ∨ E.contact s u v at hn
    rw [h.contact, h.contact] at hn
    rcases hn with (⟨rfl,a,b⟩ | ⟨rfl,a,b,c,d⟩) | (⟨rfl,a,b⟩ | ⟨rfl,a,b,c,d⟩)
    · simp [idx u _ a.symm b.symm]
    · simp [opp u (by simp [a,b]) (Fin.ext (c.trans d.symm))]
    · simp [idx u (v.2.val-1) a (by omega)]
    · simp [opp u (by simp [a,b]) (Fin.ext (d.trans c.symm))]

theorem fresh : E.FreshGroupsSmall T (n+1) := by
  intro t v
  refine ⟨n, by omega, ?_⟩
  apply ((AtMost.of_list (side v.1 n)).weaken (by simp [side])).mono
  intro x hx
  apply member.mpr
  induction hx with
  | here => rfl
  | next _ hc ih =>
    obtain ⟨s,_,_,c,ns,_⟩ := hc
    have ne : s ≠ 1+T := by
      intro eq
      apply ns
      intro r _ l
      exact (h.online _ _).mpr (by omega)
    rw [h.contact,h.contact] at c
    rcases c with (⟨_,a,_⟩ | ⟨e,_⟩) | (⟨_,a,_⟩ | ⟨e,_⟩)
    · exact a.symm.trans ih
    · contradiction
    · exact a.trans ih
    · contradiction

theorem origins (W : Nat → Nat) : E.TwoOrigins T W := by
  intro s t m v _ _ _ x y z hx _ _
  have late : 1+T ≤ s := by
    apply Nat.le_of_not_gt
    intro lt
    exact E.nobody x (hx.1 0 (by omega) (by omega))
  have pairs : x.1 = y.1 ∨ x.1 = z.1 ∨ y.1 = z.1 := by
    cases x.1 <;> cases y.1 <;> cases z.1 <;> simp
  exact pairs.imp (h.same late x y) (Or.imp (h.same late x z) (h.same late y z))

theorem classSide {t : Nat} {u v : Node n} (hb : E.Bonded T t u v) :
    u.1 = v.1 ∨ 1+T+T ≤ t := by
    induction hb with
    | self _ => exact .inl rfl
    | contact c _ =>
      rw [h.contact] at c
      rcases c with ⟨_,e,_⟩ | ⟨rfl,_⟩
      · exact .inl e
      · exact .inr (Nat.le_refl _)
    | back _ _ _ off _ => exact (off ((h.online _ _).mpr (by omega))).elim
    | keep _ _ _ ih => exact ih.imp id (fun _ => by omega)
    | symm _ ih => exact ih.imp Eq.symm id
    | trans _ _ i j =>
      rcases i with a|a
      · exact j.imp (fun e => a.trans e) id
      · exact .inr a

theorem small : E.SmallNetworksGrow T (n+1) := by
  rintro t u v hb ne ⟨m,lt,bd⟩
  have early : t < 1+T+T := by
    apply Nat.lt_of_not_ge
    intro late
    have size := bd (nodes n) distinct (fun x _ => h.merged late v x)
    simp [nodes,side] at size
    have := u.2.isLt
    omega
  have sameOr := h.classSide hb
  exact (h.allowed _ _ _).mpr ⟨by omega,ne,.inl (sameOr.resolve_right (by omega))⟩

theorem stableContacts : E.StableContacts T := by
  intro s u v hc t hs ht
  apply (h.allowed t u v).mpr
  rcases (h.contact s u v).mp hc with ⟨rfl, side, nextId⟩ | ⟨rfl, left, right, i, j⟩
  · exact ⟨hs, fun e => by subst v; omega, .inl side⟩
  · exact ⟨by omega, fun e => by subst v; simp [left] at right,
      .inr (.inl ⟨ht,i,j⟩)⟩

theorem dense (big : 51 ≤ n) : E.CutsOver T 99 0 := by
  unfold Execution.CutsOver
  have snapshot (t : Nat) (x y : Node n) : (∀ r, t ≤ r → r ≤ t → E.allowed r x y) ↔ E.allowed t x y := by
    exact ⟨fun a => a t (by omega) (by omega), fun a r hr le => (Nat.le_antisymm hr le) ▸ a⟩
  simp only [Nat.sub_zero, snapshot]
  intro t v A B _ _ dis cover
  let bad := fun p : Node n × Node n => p.1 ∈ A ∧ p.2 ∈ B ∧ ¬ E.allowed t p.1 p.2
  have detail (p : Node n × Node n) (hp : bad p) :
      1+T+T ≤ t ∧ p.1.1 ≠ p.2.1 ∧ p.1.2.val = 0 ∧ p.2.2.val = 0 := by
    obtain ⟨a,b,no⟩ := hp
    have hb : E.Bonded T t p.1 p.2 := .trans (.symm ((cover _).mpr (.inl a))) ((cover _).mpr (.inr b))
    have ne : p.1 ≠ p.2 := fun eq => dis _ a (eq.symm ▸ b)
    have pos := (h.online _ _).mp hb.onlineLeft
    have diff : p.1.1 ≠ p.2.1 := fun eq => no ((h.allowed _ _ _).mpr ⟨pos,ne,.inl eq⟩)
    have late := (h.classSide hb).resolve_left diff
    refine ⟨late,diff,?_⟩
    apply Classical.byContradiction; intro nz
    exact no ((h.allowed _ _ _).mpr ⟨pos,ne,.inr (.inr ⟨late,nz⟩)⟩)
  by_cases ex : ∃ p, bad p
  · obtain ⟨p,hp⟩ := ex
    obtain ⟨late,diff,i,j⟩ := detail p hp
    have size := (distinct (n := n)).length_le_of_subset (l₂ := A ++ B) (by
      intro x _; exact List.mem_append.mpr ((cover x).mp (h.merged late v x)))
    simp [nodes,side] at size
    have a := List.length_pos_of_mem hp.1
    have b := List.length_pos_of_mem hp.2.1
    have base := Nat.mul_le_mul_right B.length (show 1 ≤ A.length from a)
    rw [Nat.one_mul] at base
    have mul := Nat.mul_le_mul_left (A.length - 1) b
    rw [Nat.mul_one, Nat.sub_mul, Nat.one_mul] at mul
    apply ((AtMost.of_list [p]).weaken (by simp; omega)).mono
    intro q hq
    obtain ⟨_,d,r,s⟩ := detail q hq
    have eq : q.1.1 = p.1.1 := by
      apply Classical.byContradiction; intro neq
      have same : q.1.1 = p.2.1 := by revert neq diff; cases q.1.1 <;> cases p.1.1 <;> cases p.2.1 <;> simp
      have e : q.1 = p.2 := Prod.ext same (Fin.ext (r.trans j.symm))
      exact dis _ hq.1 (e.symm ▸ hp.2.1)
    have eq' : q.2.1 = p.2.1 := by
      rw [eq] at d
      revert d diff; cases p.1.1 <;> cases q.2.1 <;> cases p.2.1 <;> simp
    exact List.mem_singleton.mpr (Prod.ext (Prod.ext eq (Fin.ext (r.trans i.symm)))
      (Prod.ext eq' (Fin.ext (s.trans j.symm))))
  · intro l _ all
    cases l with
    | nil => simp
    | cons x xs => exact (ex ⟨x,all x (by simp)⟩).elim

theorem obstruction (big : 51 ≤ n) (W : Nat → Nat) :
    (E.FewChanges 5 T ∧ E.CutsOver T 99 0 ∧ E.SmallNetworksGrow T (n+1) ∧
      E.FreshGroupsSmall T (n+1) ∧ E.StableContacts T ∧ E.TwoOrigins T W) ∧ ¬ E.KeepsBonds T (3+T+T) :=
  ⟨⟨h.few, h.dense big, h.small, h.fresh, h.stableContacts, h.origins W⟩, h.failed big⟩
end Schedule
end Mesh.Cut

namespace Mesh.Execution
variable {Id Msg Mem : Type} {P : Protocol Id Msg Mem} {Δ : Nat} {E : Execution P Δ}

/-- Candidate local repair condition on a pool, not on all online nodes. -/
def PoolBudget (E : Execution P Δ) (t q : Nat) (pool : List Id) (u : Id) :=
  AtMost q (fun x => x ∈ pool ∧ ¬ E.allowed t u x)

theorem commonRelay {t q k : Nat} {pool : List Id} {u v : Id} {lost : Id → Prop}
    (hu : E.PoolBudget t q pool u) (hv : E.PoolBudget t q pool v)
    (hl : AtMost k lost) (nd : pool.Nodup) (size : q + q + k < pool.length) :
    ∃ x ∈ pool, ¬ lost x ∧ E.allowed t u x ∧ E.allowed t v x := by
  classical
  let p := fun x => decide (lost x)
  have cap := hl (pool.filter p) (nd.sublist List.filter_sublist)
    (fun x hx => by simpa [p] using (List.mem_filter.mp hx).2)
  have total := filter_split p pool
  obtain ⟨x,hx,a,b⟩ := AtMost.exists_neither hu hv
    (l := pool.filter (!p ·)) (nd.sublist List.filter_sublist) (by omega)
  obtain ⟨mem,ok⟩ := List.mem_filter.mp hx
  exact ⟨x,mem,by simpa [p] using ok, Classical.byContradiction (fun h => a ⟨mem,h⟩),
    Classical.byContradiction (fun h => b ⟨mem,h⟩)⟩
end Mesh.Execution
