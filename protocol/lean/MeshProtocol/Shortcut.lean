import MeshProtocol.EpochRun

namespace MeshProtocol.Shortcut

/-- Minimum ID of a half-open walk in the unrolled seed cycle. -/
def Least (id : Nat → Nat) (i d a : Nat) : Prop :=
  (∃ t < d, id (i+t) = a) ∧ ∀ t < d, a ≤ id (i+t)

/-- Potential tags. Delivery loss or expiration can only delete derivations. -/
inductive Tag (id : Nat → Nat) : Nat → Nat → Nat → Prop where
  | seed (i) : Tag id i 1 (id i)
  | join {i d a b} : Tag id i d a → Tag id (i+d) d b → a ≠ b →
      Tag id i (d+d) (min a b)

variable {id : Nat → Nat} {n i d a : Nat}

theorem Tag.least (h : Tag id i d a) : Least id i d a := by
  induction h with
  | seed i =>
    refine ⟨⟨0, by decide, rfl⟩, fun t ht => ?_⟩
    have : t = 0 := by omega
    simp [this]
  | @join i d a b _ _ _ l r =>
    constructor
    · obtain ⟨x, hx, ex⟩ := l.1
      obtain ⟨y, hy, ey⟩ := r.1
      by_cases h : a ≤ b
      · exact ⟨x, by omega, by omega⟩
      · exact ⟨d+y, by omega, by rw [← Nat.add_assoc, ey]; omega⟩
    · intro t ht
      by_cases h : t < d
      · have := l.2 t h; omega
      · have e := r.2 (t-d) (by omega)
        rw [show i+d+(t-d) = i+t by omega] at e
        omega

private theorem full {b j : Nat} (p : 0 < n)
    (period : ∀ x y, x % n = y % n → id x = id y)
    (hd : n ≤ d) (l : Least id i d a) (r : Least id j d b) : a ≤ b := by
  obtain ⟨t, _, e⟩ := r.1
  let u := ((j+t)%n + n - i%n)%n
  have hi := Nat.mod_lt i p
  have h := l.2 u (Nat.lt_of_lt_of_le (Nat.mod_lt _ p) hd)
  rw [← e, ← period (i+u) (j+t) (by
    unfold u
    rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
      show i%n + ((j+t)%n + n - i%n) = (j+t)%n + n by omega,
      Nat.add_mod_right, Nat.mod_mod])]
  exact h

theorem Tag.cutoff (p : 0 < n)
    (period : ∀ x y, x % n = y % n → id x = id y)
    (h : Tag id i d a) : d < 2*n := by
  cases h with
  | seed => omega
  | join l r ne =>
    apply Nat.lt_of_not_ge
    intro big
    exact ne (Nat.le_antisymm (full p period (by omega) l.least r.least)
      (full p period (by omega) r.least l.least))

/-- No useful doubling below one lap is lost to the equality test. -/
theorem distinctMinima {b : Nat}
    (unique : ∀ x y, x < y → y < x+n → id x ≠ id y)
    (short : d+d ≤ n) (l : Tag id i d a) (r : Tag id (i+d) d b) : a ≠ b := by
  obtain ⟨x, hx, ex⟩ := l.least.1
  obtain ⟨y, hy, ey⟩ := r.least.1
  rw [← ex, ← ey]
  exact unique _ _ (by omega) (by omega)

theorem safeJoin {b : Nat}
    (unique : ∀ x y, x < y → y < x+n → id x ≠ id y)
    (short : d+d ≤ n) (l : Tag id i d a) (r : Tag id (i+d) d b) :
    Tag id i (d+d) (min a b) := by
  exact Tag.join l r (distinctMinima unique short l r)

/-- The extra constant absorbs a final incomplete block of the old cycle. -/
theorem currentBound {j live k : Nat}
    (shrink : 2^j * n ≤ 3^j * (live + 15*k))
    (p : 0 < n) (period : ∀ x y, x % n = y % n → id x = id y)
    (h : Tag id i (2^j) a) : 4^j < 3^j * (2*(live + 15*k)) := by
  have t := Nat.mul_lt_mul_of_pos_left (h.cutoff p period) (Nat.pow_pos (by decide : 0 < 2) (n := j))
  rw [← Nat.mul_pow, show 2*2 = 4 by decide, Nat.mul_left_comm (2^j) 2 n] at t
  rw [Nat.mul_left_comm (3^j) 2]
  omega

open MeshProtocol.Splice

/-- Filter by the local cycle request. Even inconsistent shortcut requests
cannot perturb a reciprocal cycle decision. Old link states can differ. -/
theorem cycleProjection (physical cycle live left right extra other : Bool)
    (agree : live = true → left = right) :
    (switchLink physical live (left || extra) (right || other) && left) =
      switchLink cycle live left right := by
  cases live with
  | false => simp [switchLink]
  | true =>
    rw [agree rfl]
    cases right <;> cases physical <;> cases cycle <;> simp [switchLink]

structure Offer where
  mid : Nat
  src : Nat
  dst : Nat
  level : Nat
  label : Nat

def inbox (offers : List Offer) (up : Nat → Bool) (edge : Nat → Nat → Bool)
    (x : Nat) := offers.filter fun p =>
  up x && up p.mid && edge p.mid x && (p.src == x || p.dst == x)

variable {offers : List Offer} {up : Nat → Bool} {edge : Nat → Nat → Bool}

/-- Check both channels independently. The midpoint need only survive
the instruction round, not the subsequent switch. -/
theorem paired (channels : ∀ p ∈ offers, edge p.mid p.src = true ∧ edge p.mid p.dst = true)
    (p : Offer) (x : up p.src = true) (y : up p.dst = true) :
    p ∈ inbox offers up edge p.src ↔ p ∈ inbox offers up edge p.dst := by
  by_cases h : p ∈ offers
  · simp [inbox, h, x, y, (channels p h).1, (channels p h).2]
  · simp [inbox, h]

/-- An instruction at either surviving endpoint suffices even when
the old link was used only by the cycle. -/
theorem offerInstalled (channels : ∀ p ∈ offers, edge p.mid p.src = true ∧ edge p.mid p.dst = true)
    (p : Offer) (x : up p.src = true) (y : up p.dst = true)
    (old left right : Bool)
    (askL : p ∈ inbox offers up edge p.src → left = true)
    (askR : p ∈ inbox offers up edge p.dst → right = true)
    (got : p ∈ inbox offers up edge p.src ∨ p ∈ inbox offers up edge p.dst) :
    switchLink old true left right = true := by
  rw [← paired channels p x y, or_self] at got
  rw [askL got, askR ((paired channels p x y).mp got)]
  cases old <;> rfl

/-- Reuse the same loss cover across all layer changes in a window. -/
theorem projectedBudget {α : Type} {w : Mesh.World α} {W k : Nat}
    {physical : Nat → α → α → Prop} (role : Nat → α → α → Prop)
    (budget : w.Budget physical W k) :
    w.Budget (fun t x y => physical t x y ∧ role t x y) W k := by
  intro v b
  obtain ⟨lost, size, cover⟩ := budget v b
  exact ⟨lost, size, fun i lo hi z hv e => cover i lo hi z hv e.1⟩

/-- Local (peer, minimum ID) slots for one level. -/
structure Slots where
  back : Nat → Option (Nat × Nat)
  front : Nat → Option (Nat × Nat)

def Slots.send (s : Slots) (j m : Nat) : Option Offer :=
  match s.back m, s.front m with
  | some (x,a), some (y,b) =>
    if x == y || a == b then none else some ⟨m,x,y,j+1,min a b⟩
  | _, _ => none

def batch (s : Slots) (j : Nat) (mids : List Nat) := mids.filterMap (s.send j)

variable {s : Slots} {j : Nat} {mids : List Nat}

private theorem sent {m : Nat} {p : Offer} (h : s.send j m = some p) :
    p.mid = m ∧ (∃ a, s.back m = some (p.src,a)) ∧ (∃ b, s.front m = some (p.dst,b)) := by
  unfold Slots.send at h
  split at h
  · split at h
    · contradiction
    · cases h; exact ⟨rfl, ⟨_, by assumption⟩, ⟨_, by assumption⟩⟩
  · contradiction

theorem batchChannels
    (linked : ∀ m ∈ mids, ∀ x a, s.back m = some (x,a) ∨ s.front m = some (x,a) →
      edge m x = true) :
    ∀ p ∈ batch s j mids, edge p.mid p.src = true ∧ edge p.mid p.dst = true := by
  intro p hp
  obtain ⟨m,hm,h⟩ := List.mem_filterMap.mp hp
  obtain ⟨e,⟨a,l⟩,⟨b,r⟩⟩ := sent h
  rw [e]
  exact ⟨linked m hm _ a (.inl l), linked m hm _ b (.inr r)⟩

def Exclusive (slot : Nat → Option (Nat × Nat)) :=
  ∀ m n x a b, slot m = some (x,a) → slot n = some (x,b) → m = n

/-- Before delivery filtering, no two offers address the same source
or the same destination. Arbitrary later deletions preserve both bounds. -/
theorem batchUnique (once : mids.Nodup) (l : Exclusive s.back) (r : Exclusive s.front) :
    (batch s j mids).Pairwise (fun p q => p.src ≠ q.src ∧ p.dst ≠ q.dst) := by
  apply List.pairwise_filterMap.mpr
  refine List.Pairwise.imp (fun {m n} ne p hp q hq => ?_) once
  obtain ⟨_,⟨a,la⟩,⟨b,rb⟩⟩ := sent hp
  obtain ⟨_,⟨c,lc⟩,⟨d,rd⟩⟩ := sent hq
  exact ⟨fun e => ne (l m n _ a c la (e.symm ▸ lc)),
         fun e => ne (r m n _ b d rb (e.symm ▸ rd))⟩

private theorem oneRole (key : Offer → Nat) (x : Nat)
    (h : offers.Pairwise (fun p q => key p ≠ key q)) :
    (offers.filter fun p => key p == x).length ≤ 1 := by
  induction offers with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨avoid,tail⟩ := List.pairwise_cons.mp h
    by_cases e : key p = x
    · have empty : (ps.filter fun q => key q == x) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro q hq
        obtain ⟨mem,eq⟩ := List.mem_filter.mp hq
        exact avoid q mem (e.trans (eq_of_beq eq).symm)
      simp [e,empty]
    · simpa [List.filter_cons,e] using ih tail

/-- Count both instruction copies before testing recipient or sender survival. -/
theorem instructionPeak (once : mids.Nodup) (l : Exclusive s.back) (r : Exclusive s.front)
    (x : Nat) :
    ((batch s j mids).filter fun p => p.src == x).length +
    ((batch s j mids).filter fun p => p.dst == x).length ≤ 2 := by
  have h := batchUnique (j := j) once l r
  exact Nat.add_le_add (oneRole Offer.src x (h.imp fun e => e.1))
    (oneRole Offer.dst x (h.imp fun e => e.2))

/-- Read one level's delivered instructions. Keep marks only on open links. -/
def install (home peer : Offer → Nat) (mail : Nat → List Offer)
    (link : Nat → Nat → Bool) (x : Nat) : Option (Nat × Nat) :=
  match (mail x).find? (fun p => home p == x && link x (peer p)) with
  | none => none
  | some p => some (peer p, p.label)

def advance (offers : List Offer) (up : Nat → Bool) (edge link : Nat → Nat → Bool) : Slots :=
  let mail := inbox offers up edge
  ⟨install Offer.dst Offer.src mail link, install Offer.src Offer.dst mail link⟩

private theorem installBound (home peer : Offer → Nat) (link : Nat → Nat → Bool)
    (unique : offers.Pairwise (fun p q => peer p ≠ peer q)) :
    let slot := install home peer (inbox offers up edge) link
    Exclusive slot ∧ ∀ x y a, slot x = some (y,a) → link x y = true := by
  let slot := install home peer (inbox offers up edge) link
  have trace : ∀ x y a, slot x = some (y,a) →
      link x y = true ∧ ∃ p ∈ offers, home p = x ∧ peer p = y := by
    intro x y a h
    unfold slot install at h
    split at h
    · contradiction
    · rename_i p hp
      cases h
      have test := List.find?_some hp
      obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp test
      exact ⟨hy,p,(List.mem_filter.mp (List.mem_of_find?_eq_some hp)).1,eq_of_beq hx,rfl⟩
  refine ⟨?_,fun x y a h => (trace x y a h).1⟩
  intro x z y a b hx hz
  obtain ⟨_,p,hp,e,f⟩ := trace x y a hx
  obtain ⟨_,q,hq,g,i⟩ := trace z y b hz
  have same : p = q := List.Pairwise.forall_of_forall_of_flip
    (R := fun u v => peer u = peer v → u = v) (fun _ _ _ => rfl)
    (unique.imp fun ne eq => False.elim (ne eq))
    (unique.imp fun ne eq => False.elim (ne eq.symm)) hp hq (f.trans i.symm)
  exact e.symm.trans ((congrArg home same).trans g)

/-- The resulting slots can seed another batch. The link test may also
include losses between cutover and the next instruction round. -/
theorem advanceBound (once : mids.Nodup) (l : Exclusive s.back) (r : Exclusive s.front)
    (j : Nat) (up : Nat → Bool) (edge link : Nat → Nat → Bool) :
    let t := advance (batch s j mids) up edge link
    Exclusive t.back ∧ Exclusive t.front ∧
      ∀ m x a, t.back m = some (x,a) ∨ t.front m = some (x,a) → link m x = true := by
  have h := batchUnique (j := j) once l r
  have b := installBound (up := up) (edge := edge) Offer.dst Offer.src link (h.imp fun e => e.1)
  have f := installBound (up := up) (edge := edge) Offer.src Offer.dst link (h.imp fun e => e.2)
  exact ⟨b.1,f.1,fun m x a e => e.elim (b.2 m x a) (f.2 m x a)⟩

private theorem installHit (home peer : Offer → Nat) (link : Nat → Nat → Bool)
    (unique : offers.Pairwise (fun p q => home p ≠ home q)) (p : Offer)
    (got : p ∈ inbox offers up edge (home p)) (live : link (home p) (peer p) = true) :
    install home peer (inbox offers up edge) link (home p) = some (peer p,p.label) := by
  unfold install
  split
  · rename_i h
    exact False.elim (List.find?_eq_none.mp h p got (by simp [live]))
  · rename_i q h
    have test := List.find?_some h
    have eq := eq_of_beq (Bool.and_eq_true_iff.mp test).1
    have same : q = p := List.Pairwise.forall_of_forall_of_flip
      (R := fun u v => home u = home v → u = v) (fun _ _ _ => rfl)
      (unique.imp fun ne e => False.elim (ne e))
      (unique.imp fun ne e => False.elim (ne e.symm))
      (List.mem_filter.mp (List.mem_of_find?_eq_some h)).1 (List.mem_filter.mp got).1 eq
    rw [same]

/-- Other roles may request the same physical pair independently. -/
def cutover (offers : List Offer) (up : Nat → Bool) (edge : Nat → Nat → Bool)
    (stay : Nat → Bool) (old other : Nat → Nat → Bool) (x y : Nat) : Bool :=
  let ask := fun u v => other u v || (inbox offers up edge u).any fun p =>
    (p.src == u && p.dst == v) || (p.dst == u && p.src == v)
  switchLink (old x y) (stay x && stay y) (ask x y) (ask y x)

/-- The midpoint can leave at cutover. Both survivors obtain matching marks
from their own inboxes, whether or not the physical link already existed. -/
theorem advanceHit (once : mids.Nodup) (l : Exclusive s.back) (r : Exclusive s.front)
    (linked : ∀ m ∈ mids, ∀ x a, s.back m = some (x,a) ∨ s.front m = some (x,a) →
      edge m x = true) (p : Offer) (hp : p ∈ batch s j mids)
    (stay : Nat → Bool) (old other : Nat → Nat → Bool)
    (during : ∀ x, stay x = true → up x = true)
    (mid : up p.mid = true) (x : stay p.src = true) (y : stay p.dst = true) :
    let link := cutover (batch s j mids) up edge stay old other
    let t := advance (batch s j mids) up edge link
    link p.src p.dst = true ∧ link p.dst p.src = true ∧
      t.front p.src = some (p.dst,p.label) ∧ t.back p.dst = some (p.src,p.label) := by
  have uniq := batchUnique (j := j) once l r
  obtain ⟨a,b⟩ := batchChannels linked p hp
  let mail := inbox (batch s j mids) up edge
  have f : p ∈ mail p.src := by simp [mail,inbox,hp,during _ x,mid,a]
  have g : p ∈ mail p.dst := by simp [mail,inbox,hp,during _ y,mid,b]
  have u : (mail p.src).any (fun q => (q.src == p.src && q.dst == p.dst) ||
      (q.dst == p.src && q.src == p.dst)) = true := List.any_eq_true.mpr ⟨p,f,by simp⟩
  have v : (mail p.dst).any (fun q => (q.src == p.dst && q.dst == p.src) ||
      (q.dst == p.dst && q.src == p.src)) = true := List.any_eq_true.mpr ⟨p,g,by simp⟩
  unfold mail at u v
  intro link t
  have both : link p.src p.dst = true ∧ link p.dst p.src = true := by
    simp [link,cutover,x,y,u,v,switchLink]
  exact ⟨both.1,both.2,installHit Offer.src Offer.dst link (uniq.imp fun e => e.1) p f both.1,
    installHit Offer.dst Offer.src link (uniq.imp fun e => e.2) p g both.2⟩

private theorem origin (home peer : Offer → Nat) (stay : Nat → Bool)
    (old other : Nat → Nat → Bool) (x y a : Nat)
    (h : install home peer (inbox offers up edge) (cutover offers up edge stay old other)
      x = some (y,a)) :
    stay x = true ∧ stay y = true ∧ ∃ p ∈ offers,
      up p.mid = true ∧ home p = x ∧ peer p = y ∧ p.label = a := by
  unfold install at h
  split at h
  · contradiction
  · rename_i p hp
    cases h
    have test := List.find?_some hp
    obtain ⟨eq,live⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨mem,got⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some hp)
    simp only [Bool.and_eq_true] at got
    simp only [cutover, switchLink, Bool.and_eq_true] at live
    exact ⟨live.1.1.1.1, live.1.1.1.2, p, mem, got.1.1.2, eq_of_beq eq, rfl, rfl⟩

/-- Even a link kept by another role cannot generate a mark without a
successful midpoint transmission. Either endpoint certifies both marks. -/
theorem advanceExact (once : mids.Nodup) (l : Exclusive s.back) (r : Exclusive s.front)
    (linked : ∀ m ∈ mids, ∀ x a, s.back m = some (x,a) ∨ s.front m = some (x,a) →
      edge m x = true) (stay : Nat → Bool) (old other : Nat → Nat → Bool)
    (during : ∀ x, stay x = true → up x = true) (j x y a : Nat) :
    let ps := batch s j mids
    let t := advance ps up edge (cutover ps up edge stay old other)
    let valid := stay x = true ∧ stay y = true ∧ ∃ p ∈ ps,
      up p.mid = true ∧ p.src = x ∧ p.dst = y ∧ p.label = a
    (t.front x = some (y,a) ↔ valid) ∧ (t.back y = some (x,a) ↔ valid) := by
  intro ps t valid
  have both : valid → t.front x = some (y,a) ∧ t.back y = some (x,a) := by
    rintro ⟨hx,hy,p,hp,hm,rfl,rfl,rfl⟩
    exact (advanceHit once l r linked p hp stay old other during hm hx hy).2.2
  refine ⟨⟨origin Offer.src Offer.dst stay old other x y a, fun h => (both h).1⟩,
    ⟨fun h => ?_, fun h => (both h).2⟩⟩
  obtain ⟨hy,hx,p,hp,hm,dy,sx,la⟩ := origin Offer.dst Offer.src (offers := ps)
    (up := up) (edge := edge) stay old other y x a h
  exact ⟨hx,hy,p,hp,hm,sx,dy,la⟩

/-- One cohort follows its original order, even while other levels are
reseeded from later splices. The walk need only cover the cycle of interest. -/
structure Cohort (s : Slots) (id : Nat → Nat) (j : Nat) : Prop where
  pairedSlots : ∀ x y a, s.front x = some (y,a) ↔ s.back y = some (x,a)
  walk : ∀ i y a, s.front (id i) = some (y,a) →
    y = id (i + 2^j) ∧ Tag id i (2^j) a

/-- Test both channels before submitting a midpoint's instructions. -/
def readyMids (s : Slots) (edge : Nat → Nat → Bool) (ms : List Nat) :=
  ms.filter fun m => (s.back m).all (fun p => edge m p.1) &&
    (s.front m).all (fun p => edge m p.1)

def nextLevel (s : Slots) (j : Nat) (ms : List Nat) (up stay : Nat → Bool)
    (edge old other : Nat → Nat → Bool) : Slots :=
  let ps := batch s j (readyMids s edge ms)
  advance ps up edge (cutover ps up edge stay old other)

private theorem Cohort.exactStep (h : Cohort s id j) (once : mids.Nodup)
    (stay : Nat → Bool) (old other : Nat → Nat → Bool)
    (during : ∀ x, stay x = true → up x = true) (x y a : Nat) :
    let t := nextLevel s j mids up stay edge old other
    let valid := stay x = true ∧ stay y = true ∧ ∃ p ∈ batch s j (readyMids s edge mids),
      up p.mid = true ∧ p.src = x ∧ p.dst = y ∧ p.label = a
    (t.front x = some (y,a) ↔ valid) ∧ (t.back y = some (x,a) ↔ valid) := by
  have l : Exclusive s.back := by
    intro m n x a b f g
    have e := (h.pairedSlots x m a).mpr f
    rw [(h.pairedSlots x n b).mpr g] at e
    exact (Prod.mk.inj (Option.some.inj e)).1.symm
  have r : Exclusive s.front := by
    intro m n x a b f g
    have e := (h.pairedSlots m x a).mp f
    rw [(h.pairedSlots n x b).mp g] at e
    exact (Prod.mk.inj (Option.some.inj e)).1.symm
  have nodup : (readyMids s edge mids).Nodup := once.filter _
  have exactMarks := advanceExact nodup l r (edge := edge) (by
    intro m hm x a ha
    have e := (List.mem_filter.mp hm).2
    rcases ha with f | f <;> simp [f] at e
    · exact e.1
    · exact e.2) stay old other during j
  exact exactMarks x y a

theorem Cohort.step (h : Cohort s id j) (once : mids.Nodup)
    (stay : Nat → Bool) (old other : Nat → Nat → Bool)
    (during : ∀ x, stay x = true → up x = true) :
    Cohort (nextLevel s j mids up stay edge old other) id (j+1) := by
  have exactMarks := h.exactStep (edge := edge) once stay old other during
  constructor
  · intro x y a
    exact (exactMarks x y a).1.trans (exactMarks x y a).2.symm
  intro i y a mark
  obtain ⟨_,_,p,hp,_,hx,hy,ha⟩ := (exactMarks _ _ _).1.mp mark
  obtain ⟨m,_,send⟩ := List.mem_filterMap.mp hp
  unfold Slots.send at send
  split at send
  · rename_i x b z c left right
    split at send
    · contradiction
    · rename_i test
      cases send
      change x = id i at hx
      change z = y at hy
      change min b c = a at ha
      subst x y a
      have ne : b ≠ c := fun eq => test (by simp [eq])
      obtain ⟨em,t⟩ := h.walk i m b ((h.pairedSlots _ _ _).mpr left)
      rw [em] at right
      obtain ⟨ez,u⟩ := h.walk _ z c right
      rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc]
      exact ⟨ez, .join t u ne⟩
  · contradiction

theorem followSeed (levels : Nat → Slots)
    (pairedSeed : ∀ x y a, (levels 0).front x = some (y,a) ↔
      (levels 0).back y = some (x,a))
    (seed : ∀ i y a, (levels 0).front (id i) = some (y,a) → y = id (i+1) ∧ a = id i)
    (steps : ∀ t < j, ∃ ms up stay edge old other, List.Nodup ms ∧
      (∀ x, stay x = true → up x = true) ∧
      levels (t+1) = nextLevel (levels t) t ms up stay edge old other)
    : Cohort (levels j) id j := by
  have all : ∀ t ≤ j, Cohort (levels t) id t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨pairedSeed, ?_⟩
      intro u v b h
      obtain ⟨e,rfl⟩ := seed u v b h
      exact ⟨e, .seed u⟩
    | succ t ih =>
      intro le
      obtain ⟨ms,up,stay,edge,old,other,once,during,e⟩ := steps t le
      rw [e]
      exact (ih (by omega)).step once stay old other during
  exact all j (Nat.le_refl _)

/-- Coverage along one seed history. Only the tracked cycle must stay
online and retain its marked channels through each instruction round. -/
theorem quietCoverage (levels : Nat → Slots)
    (unique : ∀ x y, x < y → y < x+n → id x ≠ id y)
    (short : 2^j < n) (base : Cohort (levels 0) id 0)
    (seed : ∀ i, ∃ a, (levels 0).front (id i) = some (id (i+1),a))
    (steps : ∀ t < j, ∃ ms up stay edge old other, List.Nodup ms ∧
      (∀ x, stay x = true → up x = true) ∧
      (∀ i, id i ∈ readyMids (levels t) edge ms ∧ stay (id i) = true) ∧
      levels (t+1) = nextLevel (levels t) t ms up stay edge old other) :
    Cohort (levels j) id j ∧ ∀ i, ∃ a, (levels j).front (id i) = some (id (i+2^j),a) := by
  induction j with
  | zero => exact ⟨base,seed⟩
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_two] at short
    obtain ⟨h,all⟩ := ih (by omega) (fun t lt => steps t (by omega))
    obtain ⟨ms,up,stay,edge,old,other,once,during,live,e⟩ := steps j (by omega)
    rw [e]
    refine ⟨h.step once stay old other during, ?_⟩
    intro i
    rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc]
    obtain ⟨a,l⟩ := all i
    obtain ⟨b,r⟩ := all (i+2^j)
    have back := (h.pairedSlots _ _ _).mp l
    have diff := distinctMinima unique (Nat.le_of_lt short) (h.walk _ _ _ l).2 (h.walk _ _ _ r).2
    have ends := unique i (i+2^j+2^j) (by have := Nat.two_pow_pos j; omega) (by omega)
    refine ⟨min a b, (h.exactStep (edge := edge) once stay old other during _ _ _).1.mpr ?_⟩
    refine ⟨(live i).2,(live _).2,⟨id (i+2^j),id i,id (i+2^j+2^j),j+1,min a b⟩,
      List.mem_filterMap.mpr ⟨_,(live (i+2^j)).1,?_⟩,during _ (live (i+2^j)).2,rfl,rfl,rfl⟩
    simp [Slots.send,back,r,diff,ends]

/-- Follow a single seed through arbitrary later switches. The other
requests can include the new cycle and every other shortcut level. -/
theorem installedCutoff (levels : Nat → Slots)
    (pairedSeed : ∀ x y a, (levels 0).front x = some (y,a) ↔
      (levels 0).back y = some (x,a))
    (seed : ∀ i y a, (levels 0).front (id i) = some (y,a) → y = id (i+1) ∧ a = id i)
    (steps : ∀ t < j, ∃ ms up stay edge old other, List.Nodup ms ∧
      (∀ x, stay x = true → up x = true) ∧
      levels (t+1) = nextLevel (levels t) t ms up stay edge old other)
    (pos : 0 < n) (period : ∀ x y, x % n = y % n → id x = id y)
    {y : Nat} (mark : (levels j).front (id i) = some (y,a)) :
    (levels j).back y = some (id i,a) ∧ y = id (i + 2^j) ∧
    Least id i (2^j) a ∧ 2^j < 2*n := by
  have c := followSeed levels pairedSeed seed steps
  obtain ⟨dest,tag⟩ := c.walk i y a mark
  exact ⟨(c.pairedSlots _ _ _).mp mark,dest,tag.least,tag.cutoff pos period⟩

section PairLoss

variable {V : Type} {base physical : V → V → Prop}

/-- With one loss allowed and no other exits, two distinct devices may leave
    together exactly when they have no common observer. -/
def PairAllowed (edge : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ ¬ ∃ z, edge z x ∧ edge z y

/-- A new neighbor cannot be far from any old neighbor if every previously
    allowed pair of exits must remain possible. -/
theorem commonObserver (preserve : ∀ x y, PairAllowed base x y → PairAllowed physical x y)
    {z x y : V} (hx : physical z x) (hy : physical z y) (ne : x ≠ y) :
    ∃ w, base w x ∧ base w y := by
  apply Classical.byContradiction
  intro absent
  exact (preserve x y ⟨ne, absent⟩).2 ⟨z, hx, hy⟩

/-- A potential changing by at most H per base hop changes by at most 3H
    per physical hop. Each observer must retain at least one base neighbor. -/
theorem hopLimit (preserve : ∀ x y, PairAllowed base x y → PairAllowed physical x y)
    (retain : ∀ z, ∃ x, base z x ∧ physical z x)
    (f : V → Nat) (H : Nat) (bound : ∀ z x, base z x → f z ≤ f x + H ∧ f x ≤ f z + H)
    {z y : V} (hy : physical z y) : f y ≤ f z + 3 * H := by
  obtain ⟨x, bx, hx⟩ := retain z
  have a := bound z x bx
  by_cases ne : x = y
  · subst y; omega
  obtain ⟨w, wx, wy⟩ := commonObserver preserve hx hy ne
  have b := bound w x wx
  have c := bound w y wy
  omega

/-- Even without retaining any old links, an even walk can be grouped
    into pairs of edges. Each pair pays at most two base hops. -/
inductive Paired (edge : V → V → Prop) (start : V) : Nat → V → Prop where
  | nil : Paired edge start 0 start
  | step {m x z y} : Paired edge start m x → edge z x → edge z y →
      Paired edge start (m+1) y

theorem pairedLimit (preserve : ∀ x y, PairAllowed base x y → PairAllowed physical x y)
    (f : V → Nat) (H : Nat) (bound : ∀ z x, base z x → f z ≤ f x + H ∧ f x ≤ f z + H)
    {s y : V} {m : Nat} (walk : Paired physical s m y) : f y ≤ f s + m * (H + H) := by
  induction walk with
  | nil => simp
  | @step m x z y _ hx hy ih =>
    rw [Nat.succ_mul]
    by_cases ne : x = y
    · subst y; omega
    obtain ⟨w, wx, wy⟩ := commonObserver preserve hx hy ne
    have b := bound w x wx
    have c := bound w y wy
    omega

end PairLoss

section Seeds
open MeshProtocol.Splice
variable {w : Mesh.World Nat} {E : Nat → Nat → Nat → Prop} {t H h : Nat}
  {f b : Nat → List Nat} {parts : List Nat → Prop} {xs : List Nat} {x y : Nat}

private theorem firstRow (pos : 0 < h) (c : CycleRows w E t H h f (x :: xs)) :
    (f x).head? = xs.head? := by
  have r := c.cover 0 (by simp)
  simp at r
  obtain ⟨d,hd,_,eq⟩ := r
  simp [eq, List.head?_take, show d ≠ 0 by omega]

private theorem opposite (pos : 0 < h) (c : CycleRows w E t H h f xs)
    (r : CycleRows w E t H h b xs.reverse) (mem : x ∈ xs)
    (mark : (f x).head? = some y) : w.live t y ∧ E t x y ∧ (b y).head? = some x := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem mem
  have a := CycleRows.recut u (x :: v) c
  rw [List.cons_append] at a
  rw [firstRow pos a] at mark
  obtain ⟨z,eq⟩ := List.head?_eq_some_iff.mp mark
  rw [eq] at a
  have rev : CycleRows w E t H h b (z.reverse ++ [y,x]) := by
    have d := CycleRows.recut (x :: v).reverse u.reverse (by rwa [List.reverse_append] at r)
    rw [← List.reverse_append, List.cons_append, eq] at d
    simpa using d
  exact ⟨a.live y (by simp), a.ahead 0 1 (by simp) (by simp) (by decide) (by omega),
    firstRow pos (CycleRows.recut z.reverse [y,x] rev)⟩

/-- Only online devices have slots. Each reads its own two installed lists. -/
noncomputable def seedRows (w : Mesh.World Nat) (t : Nat) (f b : Nat → List Nat) : Slots := by
  classical
  exact ⟨fun y => if w.live t y then (b y).head?.map (fun x => (x,x)) else none,
    fun x => if w.live t x then (f x).head?.map (fun y => (y,x)) else none⟩

theorem seedPair (p : CycleRows.Partition w E t H h f b parts) (pos : 0 < h) (x y a : Nat) :
    (seedRows w t f b).front x = some (y,a) ↔ (seedRows w t f b).back y = some (x,a) := by
  classical
  simp [seedRows, Option.map_eq_some_iff]
  constructor
  · rintro ⟨hx,_,hy,rfl,rfl⟩
    obtain ⟨s,hs,m⟩ := p.cover x hx
    obtain ⟨c,r,_⟩ := p.installed s hs
    obtain ⟨live,_,mark⟩ := opposite pos c r m hy
    exact ⟨live,mark,rfl⟩
  · rintro ⟨hy,hx,rfl⟩
    obtain ⟨s,hs,m⟩ := p.cover y hy
    obtain ⟨c,r,_⟩ := p.installed s hs
    obtain ⟨live,_,mark⟩ := opposite pos r (by simpa using c : CycleRows w E t H h f s.reverse.reverse)
      (List.mem_reverse.mpr m) hx
    exact ⟨live,_,mark,rfl,rfl⟩

/-- The periodic order is used only to measure the span of a mark. -/
def position (s : List Nat) (ne : 0 < s.length) (i : Nat) :=
  s[i % s.length]'(Nat.mod_lt _ ne)

theorem seedStep (c : CycleRows w E t H h f xs) (pos : 0 < h) (ne : 0 < xs.length)
    (i y a : Nat) (mark : (seedRows w t f b).front (position xs ne i) = some (y,a)) :
    y = position xs ne (i+1) ∧ a = position xs ne i := by
  classical
  simp [seedRows, Option.map_eq_some_iff] at mark
  obtain ⟨_,_,head,rfl,rfl⟩ := mark
  refine ⟨?_,rfl⟩
  let j := i % xs.length
  have lt : j < xs.length := Nat.mod_lt _ ne
  obtain ⟨d,hd,_,eq⟩ := c.cover j lt
  unfold position at *
  rw [eq, List.head?_take] at head
  simp only [show d ≠ 0 by omega, ↓reduceIte, List.head?_eq_getElem?] at head
  obtain ⟨ok,e⟩ := List.getElem?_eq_some_iff.mp head
  rw [← e]
  simp only [List.length_append, List.length_drop, List.length_take] at ok
  have step : (i+1) % xs.length = (j+1) % xs.length := by
    rw [Nat.add_mod i 1, Nat.mod_eq_of_lt (show 1 < xs.length by omega)]
  by_cases next : j+1 < xs.length
  · rw [List.getElem_append_left (by simp; omega), List.getElem_drop]
    simp only [step, Nat.mod_eq_of_lt next, Nat.add_zero]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_take]
    simp [step, show j+1 = xs.length by omega]
end Seeds

section Population
open MeshProtocol.Splice Classical

/-- Even a block that disappears has a final observer. Charge earlier exits
at that device and simultaneous exits on its pre-switch links. Only the
observer's own departure can go uncharged. -/
theorem blockLoss {α : Type} {w : Mesh.World α} {E : Nat → α → α → Prop}
    {W k t : Nat} (pos : 0 < W) (budget : w.Budget E W k) (keep : Hold w E t)
    (xs : List α) (unique : xs.Nodup) (start : ∀ x ∈ xs, w.live t x)
    (clique : ∀ x ∈ xs, ∀ y ∈ xs, y ≠ x → E t x y) (r : Nat) (hr : r ≤ 5) :
    let left := (xs.filter fun x => decide (w.live (t+r) x)).length
    xs.length ≤ left + r*k + (if left = 0 then 1 else 0) := by
  let row := fun i => xs.filter fun x => decide (w.live (t+i) x)
  have charge : ∀ i ≤ 5, ∀ x ∈ row i, xs.length ≤ (row i).length + i*k := by
    intro i hi x hx
    obtain ⟨mem, alive⟩ := List.mem_filter.mp hx
    have live := of_decide_eq_true alive
    exact starLoss pos budget x xs unique live start fun j hj y hy ne now =>
      keep.untilSwitch (clique x mem y hy ne) j (by omega) (w.earlier (by omega) live) now
  change xs.length ≤ (row r).length + r*k + (if (row r).length = 0 then 1 else 0)
  induction r with
  | zero =>
    have init : row 0 = xs := List.filter_eq_self.mpr fun x hx => decide_eq_true (start x hx)
    rw [init]; omega
  | succ i ih =>
    rw [Nat.succ_mul]
    by_cases last : ∃ x, x ∈ row (i+1)
    · obtain ⟨x, hx⟩ := last
      have := charge (i+1) hr x hx
      rw [Nat.succ_mul] at this
      omega
    have empty : row (i+1) = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => last ⟨x, hx⟩
    rw [empty, List.length_nil, ite_eq_left rfl]
    by_cases prev : ∃ x, x ∈ row i
    · obtain ⟨x, hx⟩ := prev
      have bound := charge i (by omega) x hx
      obtain ⟨mem, alive⟩ := List.mem_filter.mp hx
      have live := of_decide_eq_true alive
      obtain ⟨lost, size, cover⟩ := budget x (t+i)
      have sub : row i ⊆ x :: lost := by
        intro y hy
        obtain ⟨my, ay⟩ := List.mem_filter.mp hy
        have now := of_decide_eq_true ay
        apply List.mem_cons.mpr
        by_cases ne : y = x
        · exact Or.inl ne
        refine Or.inr (cover (t+i) (by omega) (by omega) y live
          (keep.untilSwitch (clique x mem y my ne) i (by omega) live now) now ?_)
        intro next
        exact last ⟨y, List.mem_filter.mpr ⟨my, decide_eq_true (by rwa [← Nat.add_assoc])⟩⟩
      have nd : (row i).Nodup := unique.filter _
      have := nd.length_le_of_subset sub
      rw [List.length_cons] at this
      omega
    · have h := ih (by omega)
      rw [show row i = [] from List.eq_nil_iff_forall_not_mem.mpr fun x hx => prev ⟨x, hx⟩,
        List.length_nil, ite_eq_left rfl] at h
      omega

/-- Charge disjoint full blocks without slack. Only the final short prefix
of the rotated cycle needs an allowance for a departing last observer. -/
theorem cycleShrink {α : Type} {w : Mesh.World α} {E : Nat → α → α → Prop}
    {W k t H h : Nat} {f : α → List α} {xs : List α}
    (pos : 0 < W) (kp : 0 < k) (radius : 15*k ≤ h)
    (budget : w.Budget E W k) (keep : Hold w E t)
    (c : CycleRows w E t H h f xs) (r : Nat) (hr : r ≤ 5) :
    2 * (xs.length + 15*k) ≤
      3 * ((xs.filter fun x => decide (w.live (t+r) x)).length + 15*k) := by
  let ok := fun x => decide (w.live (t+r) x)
  have cost := Nat.mul_le_mul_right k hr
  have block : ∀ a b : List α, CycleRows w E t H h f (a ++ b) → a.length ≤ 15*k+1 →
      a.length ≤ (a.filter ok).length + r*k +
        (if (a.filter ok).length = 0 then 1 else 0) := by
    intro a b d len
    apply blockLoss pos budget keep a (List.nodup_append.mp d.unique).1
      (fun x hx => d.live x (List.mem_append_left _ hx)) _ r hr
    intro x hx y hy ne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    have diff : i ≠ j := by intro eq; subst j; exact ne rfl
    have ai : i < (a ++ b).length := by simp; omega
    have aj : j < (a ++ b).length := by simp; omega
    by_cases lt : i < j
    · simpa only [List.getElem_append_left hi, List.getElem_append_left hj] using
        d.ahead i j ai aj lt (by omega)
    · simpa only [List.getElem_append_left hi, List.getElem_append_left hj] using
        d.symm _ _ (d.ahead j i aj ai (by omega) (by omega))
  suffices all : ∀ n : Nat, ∀ a b : List α, a.length = n → CycleRows w E t H h f (a ++ b) →
      2 * (a.length + 15*k) ≤ 3 * ((a.filter ok).length + 15*k) by
    exact all _ xs [] rfl (by simpa)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b size d
    by_cases short : a.length ≤ 15*k+1
    · have := block a b d short
      split at this <;> omega
    let u := a.take (15*k+1)
    let v := a.drop (15*k+1)
    have eq : a = u ++ v := (List.take_append_drop _ _).symm
    have len : u.length = 15*k+1 := by simp [u, Nat.min_eq_left (by omega : 15*k+1 ≤ a.length)]
    have small : v.length < n := by simp only [v, List.length_drop]; omega
    rw [eq, List.append_assoc] at d
    have head := block u _ d (by omega)
    have tail := ih v.length small v (b ++ u) rfl (by
      rw [← List.append_assoc]; exact CycleRows.recut u (v ++ b) d)
    rw [eq, List.filter_append, List.length_append, List.length_append]
    split at head <;> omega

/-- Follow a surviving endpoint through a switch. The output may contain
additional peers from another cycle. At zero loss even the last pair cannot
leave together; a singleton only needs the tracked endpoint. -/
theorem descendantSize {α : Type} {w : Mesh.World α} {E : Nat → α → α → Prop}
    {W k t H h : Nat} {f : α → List α} {xs ys : List α} {x : α}
    (pos : 0 < W) (radius : 15*k+1 ≤ h) (budget : w.Budget E W k) (keep : Hold w E t)
    (c : CycleRows w E t H h f xs) (hx : x ∈ xs) (alive : w.live (t+5) x)
    (includeLive : ∀ y ∈ xs, w.live (t+5) y → y ∈ ys) :
    2 * (xs.length + 15*k) ≤ 3 * (ys.length + 15*k) := by
  by_cases kp : 0 < k
  · have bound := cycleShrink pos kp (by omega : 15*k ≤ h) budget keep c 5 (by decide)
    let ok := fun y => decide (w.live (t+5) y)
    have sub : xs.filter ok ⊆ ys := by
      intro y hy
      obtain ⟨mem,up⟩ := List.mem_filter.mp hy
      exact includeLive y mem (of_decide_eq_true up)
    have := (show (xs.filter ok).Nodup from c.unique.filter ok).length_le_of_subset sub
    unfold ok at this
    omega
  have zero : k = 0 := by omega
  subst k
  suffices sub : xs ⊆ ys by have := c.unique.length_le_of_subset sub; omega
  intro y hy
  apply includeLive y hy
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hy
  have d := CycleRows.recut a (y :: b) c
  change CycleRows w E t H h f (y :: (b ++ a)) at d
  cases e : b ++ a with
  | nil =>
    simp at e
    simp [e.1,e.2] at hx
    exact hx ▸ alive
  | cons z zs =>
    rw [e] at d
    have edge : E t y z := d.ahead 0 1 (by simp) (by simp) (by decide) (by omega)
    have ne : y ≠ z := by have := d.unique; simp at this; exact this.1.1
    have lost := blockLoss pos budget keep [y,z] (by simp [ne])
      (by intro u hu; exact d.live u (by simp at hu; rcases hu with rfl | rfl <;> simp))
      (by
        intro u hu v hv diff
        simp at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first | exact (diff rfl).elim | exact edge | exact d.symm _ _ edge) 5 (by decide)
    apply Classical.byContradiction
    intro gone
    by_cases up : w.live (t+5) z <;> simp [gone,up] at lost

open CycleRows CycleRows.Boundary CycleRows.Boundary.Batch

/-- Only the installed cycle projection is needed to charge old marks. -/
structure ReserveTrace {α : Type} [DecidableEq α] (w : Mesh.World α) (H k : Nat)
    (E : Nat → α → α → Prop) (groups : List α → Prop) (events : Nat → List (α × α))
    (states : Nat → Boundary α) : Prop where
  quiet : ∀ n, Quiet w E (5*n)
  partition : ∀ n, ∃ parts, Partition w E (5*n) H (H-10*k)
    (states n).front (states n).back parts ∧ ∀ x y, w.live (5*n) x → w.live (5*n) y →
      (together parts x y ↔ joined events groups n x y)

/-- Compare any seed roster with the actual network of a surviving endpoint
after arbitrarily many switches. Neither roster is a protocol input. -/
theorem batchShrink {α : Type} [DecidableEq α] {w : Mesh.World α} {H W k : Nat}
    {groups : List α → Prop} {events : Nat → List (α × α)}
    {E : Nat → α → α → Prop} {states : Nat → Boundary α}
    (inv : ReserveTrace w H k E groups events states)
    (pos : 0 < W) (budget : w.Budget E W k)
    (width : 25*k+1 ≤ H) (n j : Nat) (x : α) (xs ys : List α)
    (unique : xs.Nodup)
    (start : ∀ y ∈ xs, w.live (5*n) y ∧ joined events groups n x y)
    (alive : w.live (5*(n+j)) x)
    (finish : ∀ y, w.live (5*(n+j)) y → joined events groups (n+j) x y → y ∈ ys) :
    2^j * (xs.length + 15*k) ≤ 3^j * (ys.length + 15*k) := by
  induction j generalizing ys with
  | zero =>
    have sub : xs ⊆ ys := fun y hy => finish y (start y hy).1 (start y hy).2
    simpa using Nat.add_le_add_right (unique.length_le_of_subset sub) (15*k)
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.mul_succ] at alive finish
    have now := w.earlier (Nat.le_add_right (5*(n+j)) 5) alive
    obtain ⟨parts,p,hist⟩ := inv.partition (n+j)
    obtain ⟨s,hs,hx⟩ := p.cover x now
    have c := (p.installed s hs).1
    have prev := ih s now (by
      intro y up rel
      obtain ⟨d,hd,a,b⟩ := (hist x y now up).mpr rel
      rw [p.separate s hs d hd x hx a]; exact b)
    have step := descendantSize (ys := ys) pos (by omega : 15*k+1 ≤ H-10*k) budget
      (inv.quiet (n+j)).hold c hx alive (by
        intro y hy up
        apply finish y up
        rw [joined]
        exact Or.inl ((hist x y now (c.live y hy)).mp ⟨s,hs,hx,hy⟩))
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (2^j), Nat.mul_assoc,
      Nat.mul_assoc (3^j)]
    apply Nat.le_trans (Nat.mul_le_mul_left 2 prev)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ step

/-- Both endpoints pay for an installed level against their present network.
Only the switch survival filter needs to match the departure trace; missing
transmissions cannot inflate the bound. -/
theorem liveCutoff {w : Mesh.World Nat} {H W k : Nat}
    {groups : List Nat → Prop} {events : Nat → List (Nat × Nat)}
    {E : Nat → Nat → Nat → Prop} {states : Nat → Boundary Nat}
    (inv : ReserveTrace w H k E groups events states)
    (pos : 0 < W) (budget : w.Budget E W k)
    (width : 25*k+1 ≤ H) (n j x : Nat) (ys : List Nat)
    (levels : Nat → Slots)
    (init : levels 0 = seedRows w (5*n) (states n).front
      (states n).back)
    (steps : ∀ t < j, ∃ ms up stay edge old other, List.Nodup ms ∧
      (∀ u, stay u = true → up u = true ∧ w.live (5*(n+(t+1))) u) ∧
      levels (t+1) = nextLevel (levels t) t ms up stay edge old other)
    {y a z : Nat} (mark : (levels j).front x = some (y,a) ∨ (levels j).back y = some (x,a))
    (endpt : z = x ∨ z = y)
    (finish : w.live (5*(n+j)) z → ∀ u, w.live (5*(n+j)) u → joined events groups (n+j) z u → u ∈ ys) :
    w.live (5*(n+j)) x ∧ w.live (5*(n+j)) y ∧
    (levels j).front x = some (y,a) ∧ (levels j).back y = some (x,a) ∧
    4^j < 3^j * (2*(ys.length + 15*k)) := by
  have rad : 0 < H-10*k := by omega
  obtain ⟨parts,p,hist⟩ := inv.partition n
  have pair : ∀ u v b, (levels 0).front u = some (v,b) ↔ (levels 0).back v = some (u,b) := by
    rw [init]; exact seedPair p rad
  have live : w.live (5*(n+j)) x ∧ w.live (5*(n+j)) y := by
    cases j with
    | zero =>
      have f := mark.elim id (pair x y a).mpr
      have b := (pair x y a).mp f
      rw [init] at f b
      simp [seedRows] at f b
      exact ⟨f.1,b.1⟩
    | succ t =>
      obtain ⟨ms,up,stay,edge,old,other,_,ok,e⟩ := steps t (by omega)
      rw [e] at mark
      let ps := batch (levels t) t (readyMids (levels t) edge ms)
      rcases mark with f | b
      · have h := origin Offer.src Offer.dst (offers := ps) (up := up) (edge := edge)
          stay old other x y a f
        exact ⟨(ok x h.1).2,(ok y h.2.1).2⟩
      · have h := origin Offer.dst Offer.src (offers := ps) (up := up) (edge := edge)
          stay old other y x a b
        exact ⟨(ok x h.2.1).2,(ok y h.1).2⟩
  have finish := finish (by rcases endpt with rfl | rfl; exact live.1; exact live.2)
  have alive := live.1
  have now := w.earlier (Nat.mul_le_mul_left 5 (Nat.le_add_right n j)) alive
  obtain ⟨xs,hs,hx⟩ := p.cover x now
  have c := (p.installed xs hs).1
  obtain ⟨i,lt,e⟩ := List.getElem_of_mem hx
  have ne : 0 < xs.length := by omega
  have atX : position xs ne i = x := by simp [position, Nat.mod_eq_of_lt lt,e]
  have cohort := followSeed (j := j) (id := position xs ne) levels pair
    (by rw [init]; exact seedStep c rad ne) (by
      intro t lt
      obtain ⟨ms,up,stay,edge,old,other,d,ok,e⟩ := steps t lt
      exact ⟨ms,up,stay,edge,old,other,d,fun u hu => (ok u hu).1,e⟩)
  have f := mark.elim id (cohort.pairedSlots x y a).mpr
  refine ⟨live.1,live.2,f,(cohort.pairedSlots x y a).mp f,?_⟩
  rw [← atX] at f
  obtain ⟨dest,tag⟩ := cohort.walk i y a f
  have bound := tag.cutoff ne (fun _ _ h => getElem_congr rfl h _)
  have hz : z ∈ xs ∧ w.live (5*(n+j)) z := by
    rcases endpt with rfl | rfl
    · exact ⟨hx,live.1⟩
    · exact ⟨dest ▸ (show position xs ne (i+2^j) ∈ xs from List.getElem_mem _),live.2⟩
  have shrink := batchShrink inv pos budget width n j z xs ys c.unique
    (fun u hu => ⟨c.live u hu,(hist z u (c.live z hz.1) (c.live u hu)).mp
      ⟨xs,hs,hz.1,hu⟩⟩) hz.2 finish
  have t := Nat.mul_lt_mul_of_pos_left bound (Nat.pow_pos (by decide : 0 < 2) (n := j))
  rw [← Nat.mul_pow, show 2*2 = 4 by decide, Nat.mul_left_comm (2^j) 2 xs.length] at t
  rw [Nat.mul_left_comm (3^j) 2]
  rw [Nat.mul_add (2^j)] at shrink
  omega

/-- Every three levels more than double the ratio to the shrinkage bound. -/
theorem levelLimit {j b : Nat} (h : 4^j < 3^j * b) : j < 3*(b.log2+1) := by
  let d := b.log2+1
  have blocks : 3^(3*d) * 2^d ≤ 4^(3*d) := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le bad
  change j = 3*d+r at e
  rw [e, Nat.pow_add, Nat.pow_add, Nat.mul_right_comm (3^(3*d))] at h
  have small : 3^(3*d) * b ≤ 4^(3*d) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_log2_self)) blocks
  exact Nat.not_lt_of_ge (Nat.mul_le_mul small (Nat.pow_le_pow_left (by decide) _)) h

/-- Count occupied records, not distinct peers. The age list can have gaps.
Use `liveCutoff` at the local endpoint for each seed boundary. -/
theorem recordPeak (ages : List Nat) (distinct : ages.Nodup) (row : Nat → Slots)
    (x n k : Nat) (bound : ∀ j ∈ ages, ∀ y a,
      (row j).front x = some (y,a) ∨ (row j).back x = some (y,a) →
      4^j < 3^j * (2*(n+15*k))) :
    (ages.filter fun j => ((row j).front x).isSome).length +
    (ages.filter fun j => ((row j).back x).isSome).length ≤ 6*((2*(n+15*k)).log2+1) := by
  have side (f : Nat → Option (Nat × Nat)) (ok : ∀ j y a, f j = some (y,a) →
      (row j).front x = some (y,a) ∨ (row j).back x = some (y,a)) :
      (ages.filter fun j => (f j).isSome).length ≤ 3*((2*(n+15*k)).log2+1) := by
    have sub : ages.filter (fun j => (f j).isSome) ⊆
        List.range (3*((2*(n+15*k)).log2+1)) := by
      intro j hj
      obtain ⟨mem,someF⟩ := List.mem_filter.mp hj
      obtain ⟨⟨y,a⟩,e⟩ := Option.isSome_iff_exists.mp someF
      exact List.mem_range.mpr (levelLimit (bound j mem y a (ok j y a e)))
    have len := List.Nodup.length_le_of_subset (distinct.filter _) sub
    rw [List.length_range] at len
    exact len
  have l := side (fun j => (row j).front x) (fun _ _ _ e => Or.inl e)
  have r := side (fun j => (row j).back x) (fun _ _ _ e => Or.inr e)
  omega

private theorem roleCharge (ages : List Nat) (ps : Nat → List Offer)
    (key : Offer → Nat) (x : Nat) (occupied : Nat → Bool)
    (unique : ∀ j ∈ ages, (ps j).Pairwise (fun p q => key p ≠ key q))
    (localSlot : ∀ j ∈ ages, ∀ p ∈ ps j, key p = x → occupied j = true) :
    ((ages.flatMap ps).filter fun p => key p == x).length ≤ (ages.filter occupied).length := by
  induction ages with
  | nil => simp
  | cons j js ih =>
    have tail := ih (fun i hi => unique i (by simp [hi]))
      (fun i hi => localSlot i (by simp [hi]))
    rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
    split
    · rw [List.length_cons]
      have one := oneRole key x (unique j (by simp))
      omega
    · rename_i empty
      have noneHere : ((ps j).filter fun p => key p == x) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp e => empty (localSlot j (by simp) p hp (eq_of_beq e))
      simpa [noneHere] using (Nat.add_le_add_left tail 0)

/-- Charge every addressed instruction before delivery losses to the recipient's
old slot, even if the proposed partner leaves or both roles name one peer. -/
theorem addressedPeak (ages : List Nat) (distinct : ages.Nodup) (row : Nat → Slots)
    (ms : Nat → List Nat) (once : ∀ j ∈ ages, (ms j).Nodup)
    (pair : ∀ j ∈ ages, ∀ u v a, (row j).front u = some (v,a) ↔ (row j).back v = some (u,a))
    (x n k : Nat) (bound : ∀ j ∈ ages, ∀ y a,
      (row j).front x = some (y,a) ∨ (row j).back x = some (y,a) →
      4^j < 3^j * (2*(n+15*k))) :
    let ps := ages.flatMap fun j => batch (row j) j (ms j)
    (ps.filter fun p => p.src == x).length + (ps.filter fun p => p.dst == x).length ≤
      6*((2*(n+15*k)).log2+1) := by
  have uniq (j) (hj : j ∈ ages) := batchUnique (s := row j) (j := j) (once j hj)
    (by
      intro m q u a b l r
      have eq := ((pair j hj u m a).mpr l).symm.trans ((pair j hj u q b).mpr r)
      exact (Prod.mk.inj (Option.some.inj eq)).1)
    (by
      intro m q u a b l r
      have eq := ((pair j hj m u a).mp l).symm.trans ((pair j hj q u b).mp r)
      exact (Prod.mk.inj (Option.some.inj eq)).1)
  apply Nat.le_trans _ (recordPeak ages distinct row x n k bound)
  apply Nat.add_le_add
  · apply roleCharge ages _ Offer.src x _ (fun j hj => (uniq j hj).imp fun e => e.1)
    intro j hj p hp e
    obtain ⟨m,_,hm⟩ := List.mem_filterMap.mp hp
    obtain ⟨a,ha⟩ := (sent hm).2.1
    simp [← e, (pair j hj _ _ _).mpr ha]
  · apply roleCharge ages _ Offer.dst x _ (fun j hj => (uniq j hj).imp fun e => e.2)
    intro j hj p hp e
    obtain ⟨m,_,hm⟩ := List.mem_filterMap.mp hp
    obtain ⟨a,ha⟩ := (sent hm).2.2
    simp [← e, (pair j hj _ _ _).mp ha]

/-- The shortcut part of a call decision uses only the caller's inbox and old links. -/
def dials (ps : List Offer) (up : Nat → Bool) (edge old : Nat → Nat → Bool)
    (u v : Nat) : Bool :=
  !old u v && (inbox ps up edge u).any fun p =>
    (p.src == u && p.dst == v) || (p.dst == u && p.src == v)

/-- Count distinct partners across both call directions before switch exits.
Even an offline target can be charged: use addressed copies, not its inbox. -/
theorem dialPeak (ages : List Nat) (distinct : ages.Nodup) (row : Nat → Slots)
    (ms : Nat → List Nat) (once : ∀ j ∈ ages, (ms j).Nodup)
    (pair : ∀ j ∈ ages, ∀ u v a, (row j).front u = some (v,a) ↔ (row j).back v = some (u,a))
    (x n k : Nat) (bound : ∀ j ∈ ages, ∀ y a,
      (row j).front x = some (y,a) ∨ (row j).back x = some (y,a) →
      4^j < 3^j * (2*(n+15*k))) (up : Nat → Bool) (edge old : Nat → Nat → Bool)
    (peers : List Nat) (uniq : peers.Nodup) :
    let ps := ages.flatMap fun j => batch (row j) j (ms j)
    let call := dials ps up edge old
    (∀ y ∈ peers, call x y = true ∨ call y x = true) →
      peers.length ≤ 6*((2*(n+15*k)).log2+1) := by
  intro ps call calls
  let names := fun u => ((ps.filter fun p => p.src == u).map Offer.dst ++
    (ps.filter fun p => p.dst == u).map Offer.src)
  have both (u v) (h : call u v = true) : v ∈ names u ∧ u ∈ names v := by
    obtain ⟨p,hp,test⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    have mem := (List.mem_filter.mp hp).1
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at test
    simp only [names, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
    rcases test with ⟨l,r⟩ | ⟨r,l⟩
    · exact ⟨.inl ⟨p,⟨mem,l⟩,r⟩, .inr ⟨p,⟨mem,r⟩,l⟩⟩
    · exact ⟨.inr ⟨p,⟨mem,r⟩,l⟩, .inl ⟨p,⟨mem,l⟩,r⟩⟩
  have sub : peers ⊆ names x := fun y hy => (calls y hy).elim
    (fun h => (both x y h).1) (fun h => (both y x h).2)
  apply Nat.le_trans (uniq.length_le_of_subset sub)
  simp only [names, List.length_append, List.length_map]
  exact addressedPeak ages distinct row ms once pair x n k bound

end Population

/-- Read one output level locally, after delivery and a single shared switch. -/
def readLevel (ps : List Offer) (up : Nat → Bool) (edge link : Nat → Nat → Bool)
    (j : Nat) : Slots :=
  let mail := fun x => (inbox ps up edge x).filter fun p => p.level == j+1
  ⟨install Offer.dst Offer.src mail link, install Offer.src Offer.dst mail link⟩

private theorem taggedBatch (row : Nat → Slots) (ms : Nat → List Nat)
    (ages : List Nat) (once : ages.Nodup) (j : Nat) (mem : j ∈ ages) :
    ((ages.flatMap fun i => batch (row i) i (ms i)).filter fun p => p.level == j+1) =
      batch (row j) j (ms j) := by
  have tag (i) (p) (hp : p ∈ batch (row i) i (ms i)) : p.level = i+1 := by
    obtain ⟨m,_,h⟩ := List.mem_filterMap.mp hp
    unfold Slots.send at h
    split at h
    · split at h
      · contradiction
      · cases h; rfl
    · contradiction
  induction ages with
  | nil => contradiction
  | cons i is ih =>
    rw [List.nodup_cons] at once
    rw [List.flatMap_cons, List.filter_append]
    rcases List.mem_cons.mp mem with e | h
    · subst i
      rw [List.filter_eq_self.mpr (fun p hp => by simp [tag j p hp]),
        List.filter_eq_nil_iff.mpr (by
          intro p hp
          obtain ⟨i,hi,hp⟩ := List.mem_flatMap.mp hp
          simp [tag i p hp, show i ≠ j from fun e => once.1 (e ▸ hi)]), List.append_nil]
    · rw [List.filter_eq_nil_iff.mpr (fun p hp => by
        simp [tag i p hp, show i ≠ j from fun e => once.1 (e.symm ▸ h)]), List.nil_append]
      exact ih once.2 h

/-- The isolated handler sees all shared requests as auxiliary demand. Repeating
its own demand cannot change either endpoint's veto or open an extra link. -/
theorem sharedLevel (row : Nat → Slots) (ms : Nat → List Nat)
    (ages : List Nat) (once : ages.Nodup) (j : Nat) (mem : j ∈ ages)
    (up stay : Nat → Bool) (edge old base : Nat → Nat → Bool) :
    let ready := fun i => readyMids (row i) edge (ms i)
    let ps := ages.flatMap fun i => batch (row i) i (ready i)
    let demand := fun u v => base u v || (inbox ps up edge u).any fun p =>
      (p.src == u && p.dst == v) || (p.dst == u && p.src == v)
    readLevel ps up edge (cutover ps up edge stay old base) j =
      nextLevel (row j) j (ms j) up stay edge old demand := by
  intro ready ps demand
  let part := batch (row j) j (ready j)
  have mail (x) : ((inbox ps up edge x).filter fun p => p.level == j+1) =
      inbox part up edge x := by
    have eq : (ps.filter fun p => p.level == j+1) = part := taggedBatch row ready ages once j mem
    unfold inbox
    rw [← eq, List.filter_filter, List.filter_filter]
    simp only [Bool.and_comm]
  have absorb (u v) : (demand u v || (inbox part up edge u).any fun p =>
      (p.src == u && p.dst == v) || (p.dst == u && p.src == v)) = demand u v := by
    rw [← mail]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true]
    refine ⟨fun h => h.elim id fun hit => ?_, Or.inl⟩
    obtain ⟨p,hp,test⟩ := List.any_eq_true.mp hit
    unfold demand
    rw [Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨p,(List.mem_filter.mp hp).1,test⟩)
  have links : cutover part up edge stay old demand = cutover ps up edge stay old base := by
    funext x y
    unfold cutover
    dsimp only
    rw [absorb, absorb]
  change _ = advance part up edge (cutover part up edge stay old demand)
  rw [links]
  simp only [readLevel, advance, mail]

/-- The lists enumerate work across the network, not information supplied to
any reader. A reader uses only delivered tags and resulting links. -/
structure Switch where
  ages : List Nat
  mids : Nat → List Nat
  up : Nat → Bool
  stay : Nat → Bool
  edge : Nat → Nat → Bool
  old : Nat → Nat → Bool
  base : Nat → Nat → Bool
  distinct : ages.Nodup
  once : ∀ j ∈ ages, (mids j).Nodup
  during : ∀ x, stay x = true → up x = true

def Switch.read (a : Switch) (row : Nat → Slots) (j : Nat) :=
  let ps := a.ages.flatMap fun i => batch (row i) i (readyMids (row i) a.edge (a.mids i))
  readLevel ps a.up a.edge (cutover ps a.up a.edge a.stay a.old a.base) j

/-- Even a link kept by another role cannot resurrect a missing level. -/
theorem Switch.gap (a : Switch) (row : Nat → Slots) (j : Nat) (miss : j ∉ a.ages) :
    a.read row j = ⟨fun _ => none, fun _ => none⟩ := by
  let ps := a.ages.flatMap fun i => batch (row i) i (readyMids (row i) a.edge (a.mids i))
  have empty (x) : ((inbox ps a.up a.edge x).filter fun p => p.level == j+1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    obtain ⟨i,hi,hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
    obtain ⟨m,_,h⟩ := List.mem_filterMap.mp hp
    have ne : i ≠ j := by rintro rfl; contradiction
    unfold Slots.send at h
    split at h
    · split at h
      · contradiction
      · cases h; simp [ne]
    · contradiction
  change readLevel ps _ _ _ _ = _
  simp only [readLevel, empty]
  rfl

/-- Follow one seed through a sequence of shared switches. Skipping work can
lose coverage, but cannot create a mark of the wrong age or orientation. -/
theorem sharedHistory (a : Nat → Switch) (rows : Nat → Nat → Slots)
    (step : ∀ t j, rows (t+1) (j+1) = (a t).read (rows t) j)
    (start : Nat) (seed : Cohort (rows start 0) id 0) (j : Nat) :
    Cohort (rows (start+j) j) id j := by
  induction j with
  | zero => exact seed
  | succ j ih =>
    rw [← Nat.add_assoc, step]
    let b := a (start+j)
    by_cases mem : j ∈ b.ages
    · rw [show b.read (rows (start+j)) j = _ from
        sharedLevel (rows (start+j)) b.mids b.ages b.distinct j mem b.up b.stay b.edge b.old b.base]
      exact ih.step (b.once j mem) b.stay b.old _ b.during
    · rw [b.gap _ j mem]
      constructor <;> simp

/-- An omitted level acts like an empty sender list. This lets a single
physical trace supply every step of the population estimate. -/
theorem Switch.project (a : Switch) (row : Nat → Slots) (j : Nat) :
    ∃ ms other, ms.Nodup ∧ a.read row j =
      nextLevel (row j) j ms a.up a.stay a.edge a.old other := by
  by_cases mem : j ∈ a.ages
  · exact ⟨a.mids j, _, a.once j mem,
      sharedLevel row a.mids a.ages a.distinct j mem a.up a.stay a.edge a.old a.base⟩
  · exact ⟨[], a.base, by simp, a.gap row j mem⟩

/-- No occupied slot predates the founding snapshot, even if a switch
processes arbitrarily high indices and keeps all physical links. -/
theorem noPrehistory (a : Nat → Switch) (rows : Nat → Nat → Slots)
    (step : ∀ t j, rows (t+1) (j+1) = (a t).read (rows t) j)
    (init : ∀ j, rows 0 (j+1) = ⟨fun _ => none, fun _ => none⟩)
    (t j : Nat) (future : t < j) : rows t j = ⟨fun _ => none, fun _ => none⟩ := by
  induction t generalizing j with
  | zero => cases j with
    | zero => omega
    | succ j => exact init j
  | succ t ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨ms,other,_,eq⟩ := (a t).project (rows t) j
      rw [step, eq, ih j (by omega)]
      have empty (l : List Nat) : batch ⟨fun _ => none, fun _ => none⟩ j l = [] := by
        unfold batch
        induction l <;> simp_all only [List.filterMap_nil, List.filterMap_cons, Slots.send]
      unfold nextLevel
      simp only [empty]
      rfl

open MeshProtocol.Splice CycleRows CycleRows.Boundary CycleRows.Boundary.Batch

/-- Bound a local mark at an arbitrary boundary. Neither its seed date nor
an isolated execution of its level is needed as input. -/
theorem sharedCutoff {w : Mesh.World Nat} {H W k : Nat}
    {groups : List Nat → Prop} {events : Nat → List (Nat × Nat)}
    {E : Nat → Nat → Nat → Prop} {states : Nat → Boundary Nat}
    (inv : ReserveTrace w H k E groups events states)
    (pos : 0 < W) (budget : w.Budget E W k)
    (width : 25*k+1 ≤ H) (sw : Nat → Switch) (rows : Nat → Nat → Slots)
    (fresh : ∀ n, rows n 0 = seedRows w (5*n) (states n).front
      (states n).back)
    (init : ∀ j, rows 0 (j+1) = ⟨fun _ => none, fun _ => none⟩)
    (step : ∀ t j, rows (t+1) (j+1) = (sw t).read (rows t) j)
    (alive : ∀ t u, (sw t).stay u = true → w.live (5*(t+1)) u)
    (t j x : Nat) (ys : List Nat) {y a z : Nat}
    (mark : (rows t j).front x = some (y,a) ∨ (rows t j).back y = some (x,a))
    (endpt : z = x ∨ z = y)
    (finish : w.live (5*t) z → ∀ u, w.live (5*t) u → joined events groups t z u → u ∈ ys) :
    w.live (5*t) x ∧ w.live (5*t) y ∧
    (rows t j).front x = some (y,a) ∧ (rows t j).back y = some (x,a) ∧
    4^j < 3^j * (2*(ys.length + 15*k)) := by
  have le : j ≤ t := by
    apply Classical.byContradiction
    intro h
    rw [noPrehistory sw rows step init t j (by omega)] at mark
    simp at mark
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm j n] at *
  have result := liveCutoff inv pos budget width n j x ys
    (fun i => rows (n+i) i) (fresh n) (by
      intro i _
      obtain ⟨ms,other,once,eq⟩ := (sw (n+i)).project (rows (n+i)) i
      refine ⟨ms,(sw (n+i)).up,(sw (n+i)).stay,(sw (n+i)).edge,(sw (n+i)).old,
        other,once,fun u hu => ⟨(sw (n+i)).during u hu, ?_⟩, ?_⟩
      · rw [← Nat.add_assoc]; exact alive _ _ hu
      · rw [← Nat.add_assoc, step]; exact eq) mark endpt finish
  exact result

open Classical

/-- The cycle handler reads only its own channels. Auxiliary requests are
combined before either endpoint decides whether to close a physical link. -/
noncomputable def demand (w : Mesh.World Nat) (E : Nat → Nat → Nat → Prop)
    (t H : Nat) (s : Boundary Nat) (events : List (Nat × Nat)) (x y : Nat) :=
  let mail := collect (fun u => decide (w.live (t+4) u)) s.front s.back
    (collect (fun u => decide (w.live (t+3) u)) s.front s.back
      (receipts w E t H s.front s.back events))
  let f := readMail H false x (plan w E t H s.front x) (mail x)
  let b := readMail H true x (plan w E t H s.back x) (mail x)
  decide (x ≠ y ∧ (y ∈ f ∨ y ∈ b))

/-- One physical switch preserves the cycle role even when an auxiliary
link was already open. Charge the projected channels to the physical window
before deriving reciprocity, so the switch needs no separate cycle budget. -/
theorem physicalStep {w : Mesh.World Nat} {t H W k : Nat}
    {P role : Nat → Nat → Nat → Prop} {s : Boundary Nat} {parts : List Nat → Prop}
    {rel : Nat → Nat → Prop} {events : List (Nat × Nat)}
    (part : Partition w (fun i x y => P i x y ∧ role i x y) t H (H-10*k) s.front s.back parts)
    (hist : ∀ x y, w.live t x → w.live t y → (together parts x y ↔ rel x y))
    (sep : events.Pairwise (independent rel))
    (valid : ∀ z r, (z,r) ∈ events → ¬rel z r ∧ w.live (t+5) z ∧ w.live (t+5) r)
    (pos : 0 < W) (budget : w.Budget P W k)
    (q : Quiet w (fun i x y => P i x y ∧ role i x y) t) (width : 25*k+1 ≤ H)
    (extra : Nat → Nat → Bool) :
    let E := fun i x y => P i x y ∧ role i x y
    let pick := demand w E t H s events
    ∀ x y, (decide (w.live (t+5) x) && switchLink (decide (P (t+4) x y))
      (decide (w.live (t+5) y)) (pick x y || extra x y) (pick y x || extra y x) &&
      pick x y) = true ↔ (Batch.step w H t E s events).links x y := by
  intro E pick x y
  have plans := part.callerPlans hist sep valid pos (projectedBudget role budget) q width rfl
  have agree (hx : w.live (t+5) x) (hy : w.live (t+5) y) : pick x y = pick y x := by
    apply mutualTargets (alive := fun u => decide (w.live (t+4) u))
      (fun u hu => plans u (of_decide_eq_true hu)) pick
    · intro u v; exact decide_eq_true_iff
    · exact decide_eq_true (w.earlier (show t+4 ≤ t+5 by omega) hy)
    · exact decide_eq_true (w.earlier (show t+4 ≤ t+5 by omega) hx)
  let old := @decide (E (t+4) x y) (Classical.propDecidable _)
  change _ ↔ (decide (w.live (t+5) x) && switchLink old
    (decide (w.live (t+5) y)) (pick x y) (pick y x)) = true
  by_cases hx : w.live (t+5) x
  · rw [decide_eq_true hx, Bool.true_and, Bool.true_and,
      cycleProjection _ old _ _ _ _ _ (fun h => agree hx (of_decide_eq_true h))]
  · simp [hx]

/-- Filter the computed lists by the observed cycle channels, not by all
physical links. An expired shortcut may still be open for another role. -/
noncomputable def refresh (w : Mesh.World Nat) (E : Nat → Nat → Nat → Prop)
    (t H : Nat) (s : Boundary Nat) (pairs : List (Nat × Nat)) : Boundary Nat :=
  let mail := collect (fun x => decide (w.live (t+4) x)) s.front s.back
    (collect (fun x => decide (w.live (t+3) x)) s.front s.back
      (receipts w E t H s.front s.back pairs))
  let row := fun dir r x => (readMail H dir x (plan w E t H r x) (mail x)).filter
    (fun y => decide (E (t+5) x y))
  ⟨E (t+5), row false s.front, row true s.back⟩

section Physical
variable {w : Mesh.World Nat} {H W k : Nat} {P role : Nat → Nat → Nat → Prop}
  {groups : List Nat → Prop} {ids : Nat → List Nat} {events : Nat → List (Nat × Nat)}
  {states : Nat → Boundary Nat}

/-- Interface for a shared trace. The extra requests can vary arbitrarily;
only the physical graph is subject to the rolling loss limit. -/
structure Shared (w : Mesh.World Nat) (H W k : Nat) (P role : Nat → Nat → Nat → Prop)
    (groups : List Nat → Prop) (ids : Nat → List Nat) (events : Nat → List (Nat × Nat))
    (states : Nat → Boundary Nat) : Prop where
  cover : ∀ x, w.live 0 x → ∃ s, groups s ∧ x ∈ s
  base : ∀ s, groups s → s.Nodup ∧ s.length ≤ H+1 ∧
    ∀ x ∈ s, w.live 0 x ∧ ids x = s ∧ ∀ y, (P 0 x y ∧ role 0 x y) ↔ y ∈ s ∧ y ≠ x
  online : ∀ x y, P 0 x y → w.live 0 x
  start : states 0 = seed (fun x y => P 0 x y ∧ role 0 x y) ids
  sep : ∀ n, (events n).Pairwise (independent (joined events groups n))
  valid : ∀ n z r, (z,r) ∈ events n → ¬joined events groups n z r ∧
    w.live (5*n+5) z ∧ w.live (5*n+5) r
  pos : 0 < W
  budget : w.Budget P W k
  width : 25*k+1 ≤ H
  quiet : ∀ n, Quiet w (fun i x y => P i x y ∧ role i x y) (5*n)
  next : ∀ n, states (n+1) = refresh w (fun i x y => P i x y ∧ role i x y)
    (5*n) H (states n) (events n)
  change : ∀ n, ∃ extra : Nat → Nat → Bool,
    let t := 5*n
    let pick := demand w (fun i x y => P i x y ∧ role i x y) t H (states n) (events n)
    ∀ x y, (P (t+5) x y ∧ role (t+5) x y) ↔
      (decide (w.live (t+5) x) && switchLink (decide (P (t+4) x y))
        (decide (w.live (t+5) y)) (pick x y || extra x y) (pick y x || extra y x) &&
        pick x y) = true

theorem Shared.reserves (a : Shared w H W k P role groups ids events states) (n : Nat) :
    ∃ parts, Partition w (fun i x y => P i x y ∧ role i x y) (5*n) H (H-10*k)
      (states n).front (states n).back parts ∧ ∀ x y, w.live (5*n) x → w.live (5*n) y →
        (together parts x y ↔ joined events groups n x y) := by
  let E := fun i x y => P i x y ∧ role i x y
  induction n with
  | zero =>
    rw [a.start]
    exact ⟨groups, Partition.founding (E := E) ids (Nat.sub_le _ _) a.cover a.base
      (fun x y h => a.online x y h.1), fun _ _ _ _ => Iff.rfl⟩
  | succ n ih =>
    obtain ⟨parts,part,hist⟩ := ih
    obtain ⟨extra,change⟩ := a.change n
    have proj := physicalStep part hist (a.sep n) (a.valid n) a.pos a.budget
      (a.quiet n) a.width extra
    have eq (x y : Nat) : E (5*n+5) x y ↔
        (Batch.step w H (5*n) E (states n) (events n)).links x y :=
      (change x y).trans (proj x y)
    have install : states (n+1) = Batch.step w H (5*n) E (states n) (events n) := by
      have links := funext fun x => funext fun y => propext (eq x y)
      rw [a.next]
      change refresh w E _ _ _ _ = _
      unfold refresh
      simp only [links, Batch.step]
      congr 1 <;> funext x <;> apply congrArg (fun p => List.filter p _) <;>
        funext y <;> exact Bool.eq_iff_iff.mpr decide_eq_true_iff
    rw [Nat.mul_succ,install,joined]
    exact part.assemble hist (a.sep n) (a.valid n) (part.concurrentBands hist (a.sep n)
      (a.valid n) a.pos (projectedBudget role a.budget) (a.quiet n) a.width rfl eq)

theorem Shared.continuous (a : Shared w H W k P role groups ids events states)
    (s x y : Nat) (hx : w.live s x) (hy : w.live s y)
    (pair : joined events groups (s/5) x y) : Mesh.Path (P s) x y := by
  obtain ⟨parts,part,hist⟩ := a.reserves (s/5)
  obtain ⟨d,hd,xd,yd⟩ := (hist x y (w.earlier (by omega) hx) (w.earlier (by omega) hy)).mpr pair
  obtain ⟨i,u,rfl⟩ := List.mem_iff_getElem.mp xd
  obtain ⟨j,v,rfl⟩ := List.mem_iff_getElem.mp yd
  have wide : s%5*k < H-10*k := by
    have := Nat.mul_le_mul_right k (show s%5 ≤ 4 by omega)
    have := a.width
    omega
  have paths := (part.installed d hd).1.spanPaths a.pos (projectedBudget role a.budget)
    (a.quiet (s/5)).hold (s%5) (by omega) wide
  rw [show 5*(s/5)+s%5 = s by omega] at paths
  have lift {b c} (p : Mesh.Path (fun x y => P s x y ∧ role s x y) b c) : Mesh.Path (P s) b c := by
    induction p with
    | here => exact .here
    | step _ e ih => exact .step ih e.1
  by_cases le : i ≤ j
  · exact lift (paths i j u v le hx hy).1
  exact lift (paths j i v u (by omega) hy hx).2

end Physical

namespace Engine

structure Frame where
  graph : Nat → Nat → Prop
  tag : Nat → Nat → Prop
  rows : Boundary Nat

variable (w : Mesh.World Nat) (H : Nat) (ids : Nat → List Nat)
  (initial : Nat → Nat → Prop) (events : Nat → List (Nat × Nat))
  (aux : Nat → Nat → Nat → Bool)

private def keep (s : Frame) (t : Nat) : Nat → Nat → Nat → Prop
  | 0 => s.graph
  | i+1 => fun x y => keep s t i x y ∧ w.live (t+i+1) x ∧ w.live (t+i+1) y

noncomputable def transition (n : Nat) (s : Frame) (extra : Nat → Nat → Bool) : Frame :=
    let t := 5*n
    let old := fun x y => s.graph x y ∧ s.tag x y
    let pick := demand w (fun _ => old) t H s.rows (events n)
    let want := fun x y => pick x y || extra x y
    let graph := fun x y => (decide (w.live (t+5) x) &&
      switchLink (decide (keep w s t 4 x y)) (decide (w.live (t+5) y))
        (want x y) (want y x)) = true
    let snapshots := fun i => if i = t then old else fun x y => graph x y ∧ pick x y = true
    ⟨graph, fun x y => pick x y = true, refresh w snapshots t H s.rows (events n)⟩

/-- Auxiliary requests are a parameter of the transport, not a source of
IDs for the cycle. Compute the switch before filtering either reserve. -/
noncomputable def run : Nat → Frame
  | 0 => ⟨initial, fun _ _ => True, seed (fun x y => initial x y ∧ True) ids⟩
  | n+1 => transition w H events n (run n) (aux n)

local notation "S" => run w H ids initial events aux
noncomputable def physical (i : Nat) := keep w (S (i/5)) (5*(i/5)) (i%5)
noncomputable def tags (i : Nat) := (S (i/5)).tag
local notation "P" => physical w H ids initial events aux
local notation "A" => tags w H ids initial events aux
local notation "E" => (fun i x y => P i x y ∧ A i x y)

theorem within (n i : Nat) (hi : i < 5) :
    P (5*n+i) = keep w (S n) (5*n) i ∧ A (5*n+i) = (S n).tag := by
  unfold physical tags
  rw [show (5*n+i)/5 = n by omega, show (5*n+i)%5 = i by omega]
  exact ⟨rfl,rfl⟩

private theorem localRefresh (t : Nat) (F G : Nat → Nat → Nat → Prop)
    (s : Boundary Nat) (xs : List (Nat × Nat)) (first : F t = G t)
    (last : F (t+5) = G (t+5)) : refresh w F t H s xs = refresh w G t H s xs := by
  have p : plan w F t H = plan w G t H :=
    congrArg (fun g => plan w (fun _ => g) t H) first
  have r : receipts w F t H = receipts w G t H :=
    congrArg (fun g => receipts w (fun _ => g) t H) first
  simp only [refresh, r, p, last]

theorem realizes {groups : List Nat → Prop} {W k : Nat}
    (cover : ∀ x, w.live 0 x → ∃ s, groups s ∧ x ∈ s)
    (base : ∀ s, groups s → s.Nodup ∧ s.length ≤ H+1 ∧
      ∀ x ∈ s, w.live 0 x ∧ ids x = s ∧ ∀ y, initial x y ↔ y ∈ s ∧ y ≠ x)
    (online : ∀ x y, initial x y → w.live 0 x)
    (sep : ∀ n, (events n).Pairwise (independent (joined events groups n)))
    (valid : ∀ n z r, (z,r) ∈ events n → ¬joined events groups n z r ∧
      w.live (5*n+5) z ∧ w.live (5*n+5) r)
    (pos : 0 < W) (budget : w.Budget P W k) (width : 25*k+1 ≤ H) :
    Shared w H W k P A groups ids events (fun n => (S n).rows) := by
  have atTime (n : Nat) : E (5*n) = fun x y => (S n).graph x y ∧ (S n).tag x y := by
    obtain ⟨p,a⟩ := within w H ids initial events aux n 0 (by decide)
    simp only [Nat.add_zero,keep] at p a
    simp only [p,a]
  refine ⟨cover, ?_, online, rfl, sep, valid, pos, budget, width, ?_, ?_, ?_⟩
  · intro s hs
    have a := base s hs
    exact ⟨a.1,a.2.1,fun x hx => ⟨(a.2.2 x hx).1,(a.2.2 x hx).2.1,fun y =>
      (show initial x y ∧ True ↔ initial x y from ⟨And.left,fun h => ⟨h,trivial⟩⟩).trans
        ((a.2.2 x hx).2.2 y)⟩⟩
  · intro n i hi x y
    obtain ⟨p,a⟩ := within w H ids initial events aux n i (by omega)
    obtain ⟨q,b⟩ := within w H ids initial events aux n (i+1) (by omega)
    simp only [Nat.add_assoc, p,a,q,b,keep]
    exact ⟨fun ⟨⟨e,l⟩,r⟩ => ⟨⟨e,r⟩,l⟩, fun ⟨⟨e,r⟩,l⟩ => ⟨⟨e,l⟩,r⟩⟩
  · intro n
    have last := atTime (n+1)
    rw [Nat.mul_succ] at last
    rw [run, transition] at last ⊢
    dsimp only
    apply localRefresh w H (5*n) _ E (S n).rows (events n)
    · rw [ite_eq_left rfl]
      exact (atTime n).symm
    · simp only [show 5*n+5 ≠ 5*n by omega, ↓reduceIte]
      exact last.symm
  · intro n
    refine ⟨aux n, ?_⟩
    have last := atTime (n+1)
    rw [Nat.mul_succ] at last
    have p := (within w H ids initial events aux n 4 (by decide)).1
    dsimp only
    intro x y
    have eq := congrFun (congrFun last x) y
    dsimp only at eq
    rw [eq,run,transition,p]
    have d : demand w E (5*n) H = demand w (fun _ x y => (S n).graph x y ∧ (S n).tag x y) (5*n) H :=
      congrArg (fun g => demand w (fun _ => g) (5*n) H) (atTime n)
    simp only [d, Bool.and_eq_true]

structure Combined where
  frame : Frame
  levels : Nat → Slots

/-- The roster enumerates simultaneous senders in the semantics. No recipient
reads it. Channel tests precede delivery; old-link tests follow it. -/
noncomputable def dispatch (roster : {xs : List Nat // xs.Nodup}) (n : Nat) (s : Frame) : Switch where
  ages := List.range (n+1)
  mids := fun _ => roster.val
  up := fun x => decide (w.live (5*n+4) x)
  stay := fun x => decide (w.live (5*n+5) x)
  edge := fun x y => decide (keep w s (5*n) 3 x y)
  old := fun x y => decide (keep w s (5*n) 4 x y)
  base := demand w (fun _ x y => s.graph x y ∧ s.tag x y) (5*n) H s.rows (events n)
  distinct := List.nodup_range
  once := fun _ _ => roster.property
  during := by
    intro x h
    exact decide_eq_true (w.earlier (by omega : 5*n+4 ≤ 5*n+5) (of_decide_eq_true h))

def packets (a : Switch) (r : Nat → Slots) :=
  a.ages.flatMap fun i => batch (r i) i (readyMids (r i) a.edge (a.mids i))

def localOffer (edge : Nat → Nat → Bool) (x : Nat) (s : Slots) (i : Nat) :=
  if (s.back x).all (fun p => edge x p.1) && (s.front x).all (fun p => edge x p.1)
  then s.send i x else none

private theorem bySender (edge : Nat → Nat → Bool) (x : Nat) (s : Slots) (i : Nat)
    (ms : List Nat) (once : ms.Nodup) :
    (batch s i (readyMids s edge ms)).filter (fun p => p.mid == x) =
      if x ∈ ms then (localOffer edge x s i).toList else [] := by
  have one (m : Nat) : ((localOffer edge m s i).toList.filter (fun p => p.mid == x)) =
      if x = m then (localOffer edge x s i).toList else [] := by
    by_cases h : x = m
    · subst m
      simp only [ite_true]
      apply List.filter_eq_self.mpr
      intro p hp
      simp [localOffer] at hp
      exact beq_iff_eq.mpr (sent hp.2).1
    · rw [ite_eq_right h]
      apply List.filter_eq_nil_iff.mpr
      intro p hp he
      simp [localOffer] at hp
      exact h ((beq_iff_eq.mp he).symm.trans (sent hp.2).1)
  induction ms with
  | nil => simp [batch, readyMids]
  | cons m ms ih =>
    obtain ⟨miss, tail⟩ := List.nodup_cons.mp once
    have step : batch s i (readyMids s edge (m :: ms)) =
        (localOffer edge m s i).toList ++ batch s i (readyMids s edge ms) := by
      simp only [batch, readyMids, List.filterMap_filter, List.filterMap_cons, localOffer]
      split <;> rename_i eq <;> rw [eq] <;> rfl
    rw [step, List.filter_append, one, ih tail]
    by_cases h : x = m
    · subst m; simp [miss]
    · simp [h]

/-- A sender can traverse just its ordered incoming marks. The filter describes
which keys to store, not a scan of the epoch counter at send time. -/
theorem sparsePackets (a : Switch) (r : Nat → Slots) (x : Nat)
    (listed : ∀ i ∈ a.ages, x ∈ a.mids i) :
    (packets a r).filter (fun p => p.mid == x) =
      (a.ages.filter fun i => ((r i).back x).isSome).filterMap
        (fun i => localOffer a.edge x (r i) i) := by
  unfold packets
  rw [List.filter_flatMap]
  have once := a.once
  generalize a.ages = js at listed once ⊢
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [List.flatMap_cons, bySender _ _ _ _ _ (once i (by simp)),
      ite_eq_left (listed i (by simp)), ih (fun j hj => listed j (by simp [hj]))
        (fun j hj => once j (by simp [hj]))]
    cases h : (r i).back x with
    | none => simp [h, localOffer, Slots.send]
    | some p =>
      simp only [List.filter_cons, h, Option.isSome_some, ite_true, List.filterMap_cons]
      cases localOffer a.edge x (r i) i <;> rfl

def requests (a : Switch) (r : Nat → Slots) (u v : Nat) :=
  (inbox (packets a r) a.up a.edge u).any fun p =>
    (p.src == u && p.dst == v) || (p.dst == u && p.src == v)

variable (roster : {xs : List Nat // xs.Nodup})

noncomputable def combined : Nat → Combined
  | 0 =>
    let s := run w H ids initial events (fun _ _ _ => false) 0
    ⟨s, fun j => if j = 0 then seedRows w 0 s.rows.front s.rows.back
      else ⟨fun _ => none, fun _ => none⟩⟩
  | n+1 =>
    let c := combined n
    let a := dispatch w H events roster n c.frame
    let s := transition w H events n c.frame (requests a c.levels)
    ⟨s, fun j => match j with
      | 0 => seedRows w (5*(n+1)) s.rows.front s.rows.back
      | i+1 => a.read c.levels i⟩

local notation "C" => combined w H ids initial events roster
noncomputable def emitted (n : Nat) :=
  requests (dispatch w H events roster n (C n).frame) (C n).levels

/-- Project the entire execution, not just switches satisfying a loss test. -/
theorem projection (n : Nat) :
    (run w H ids initial events (emitted w H ids initial events roster) n) = (C n).frame := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih]; rfl

/-- The marks are filtered by precisely the graph used to renew the reserve. -/
theorem sameGraph (n x y : Nat) :
    let a := dispatch w H events roster n (C n).frame
    (C (n+1)).frame.graph x y ↔
      cutover (packets a (C n).levels) a.up a.edge a.stay a.old a.base x y = true := by
  suffices ∀ b l r u v : Bool, (l && switchLink b r u v) = true ↔
      switchLink b (l && r) u v = true by exact this _ _ _ _ _
  intros b l r u v
  cases l <;> simp [switchLink]

/-- Build a local list in mailbox order. No level counter or old marks are inputs. -/
def indexMail (home peer : Offer → Nat) (mail : List Offer) (linked : Nat → Bool) (x : Nat) :=
  mail.filter fun p => home p == x && linked (peer p)

def lookupMark (peer : Offer → Nat) (records : List Offer) (level : Nat) :=
  (records.find? fun p => p.level == level).map fun p => (peer p, p.label)

theorem indexSize (home peer : Offer → Nat) (mail : List Offer) (linked : Nat → Bool) (x : Nat) :
    (indexMail home peer mail linked x).length ≤ mail.length := List.length_filter_le _ _

private theorem indexLookup (home peer : Offer → Nat) (mail : Nat → List Offer)
    (link : Nat → Nat → Bool) (x j : Nat) :
    lookupMark peer (indexMail home peer (mail x) (link x) x) j =
      install home peer (fun y => (mail y).filter fun p => p.level == j) link x := by
  unfold lookupMark indexMail install
  rw [List.find?_filter, List.find?_filter]
  simp only [and_comm]
  split <;> simp_all

/-- One pass per direction suffices for all positive levels, even if a
midpoint delivered to only one endpoint or the final switch lost a peer. -/
theorem sparseInstall (n x : Nat) :
    let a := dispatch w H events roster n (C n).frame
    let mail := inbox (packets a (C n).levels) a.up a.edge x
    let linked := fun y => decide ((C (n+1)).frame.graph x y)
    let back := indexMail Offer.dst Offer.src mail linked x
    let front := indexMail Offer.src Offer.dst mail linked x
    ∀ j, lookupMark Offer.src back (j+1) = ((C (n+1)).levels (j+1)).back x ∧
      lookupMark Offer.dst front (j+1) = ((C (n+1)).levels (j+1)).front x := by
  intro a mail linked back front j
  have eq : linked = cutover (packets a (C n).levels) a.up a.edge a.stay a.old a.base x := by
    funext y
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans (sameGraph w H ids initial events roster n x y)
  unfold back front mail
  rw [eq]
  exact ⟨indexLookup _ _ (inbox (packets a (C n).levels) a.up a.edge)
    (cutover (packets a (C n).levels) a.up a.edge a.stay a.old a.base) x (j+1),
    indexLookup _ _ (inbox (packets a (C n).levels) a.up a.edge)
    (cutover (packets a (C n).levels) a.up a.edge a.stay a.old a.base) x (j+1)⟩

local notation "D" => emitted w H ids initial events roster

private theorem accounting {groups : List Nat → Prop} {W k : Nat}
    (trace : Shared w H W k (physical w H ids initial events D)
      (tags w H ids initial events D) groups ids events
      (fun n => (run w H ids initial events D n).rows))
    (t x : Nat) (ys : List Nat)
    (finish : ∀ u, w.live (5*t) u → joined events groups t x u → u ∈ ys)
    : let r := (C t).levels
      (∀ j u v a, (r j).front u = some (v,a) ↔ (r j).back v = some (u,a)) ∧
      ∀ j y a, (r j).front x = some (y,a) ∨ (r j).back x = some (y,a) →
        4^j < 3^j * (2*(ys.length+15*k)) := by
  let sw := fun n => dispatch w H events roster n (C n).frame
  have inv : ReserveTrace w H k (fun i u v => physical w H ids initial events D i u v ∧
      tags w H ids initial events D i u v) groups events
      (fun n => (run w H ids initial events D n).rows) := ⟨trace.quiet, trace.reserves⟩
  have cut := sharedCutoff inv trace.pos (projectedBudget _ trace.budget) trace.width sw
    (fun n => (C n).levels) (by
      intro n
      rw [projection w H ids initial events roster n]
      cases n <;> rfl) (by intro j; rfl) (by intro n j; rfl) (by
      intro n u h
      rw [Nat.mul_succ]
      exact of_decide_eq_true h) t
  constructor
  · intro j u v a
    obtain ⟨parts,p,hist⟩ := trace.reserves t
    obtain ⟨s,hs⟩ : ∃ s : List Nat, w.live (5*t) u → ∀ z, w.live (5*t) z →
        joined events groups t u z → z ∈ s := by
      by_cases up : w.live (5*t) u
      · obtain ⟨s,hs,hu⟩ := p.cover u up
        refine ⟨s, fun _ z hz rel => ?_⟩
        obtain ⟨d,hd,l,r⟩ := (hist u z up hz).mpr rel
        rw [p.separate s hs d hd u hu l]; exact r
      · exact ⟨[], fun h => (up h).elim⟩
    have h := fun m => cut j u s (y := v) (a := a) m (.inl rfl) hs
    exact ⟨fun f => (h (.inl f)).2.2.2.1, fun b => (h (.inr b)).2.2.1⟩
  intro j y a mark
  rcases mark with f | b
  · exact (cut j x ys (y := y) (a := a) (.inl f) (.inl rfl) (fun _ => finish)).2.2.2.2
  · exact (cut j y ys (y := x) (a := a) (.inr b) (.inr rfl) (fun _ => finish)).2.2.2.2

/-- Charge both directions to the reader's current network. The list used
for counting need not be known to any device. -/
theorem occupied {groups : List Nat → Prop} {W k : Nat}
    (trace : Shared w H W k (physical w H ids initial events D)
      (tags w H ids initial events D) groups ids events
      (fun n => (run w H ids initial events D n).rows))
    (t x : Nat) (ys : List Nat)
    (finish : ∀ u, w.live (5*t) u → joined events groups t x u → u ∈ ys)
    (ages : List Nat) (distinct : ages.Nodup) :
    (ages.filter fun j => (((C t).levels j).front x).isSome).length +
    (ages.filter fun j => (((C t).levels j).back x).isSome).length ≤
      6*((2*(ys.length+15*k)).log2+1) := by
  exact recordPeak ages distinct (C t).levels x ys.length k fun j _ =>
    (accounting w H ids initial events roster trace t x ys finish).2 j

/-- Count instructions before delivery and distinct shortcut call partners
before switch exits. Both costs refer to the same physical execution. -/
theorem incoming {groups : List Nat → Prop} {W k : Nat}
    (trace : Shared w H W k (physical w H ids initial events D)
      (tags w H ids initial events D) groups ids events
      (fun n => (run w H ids initial events D n).rows))
    (t x : Nat) (ys : List Nat)
    (finish : ∀ u, w.live (5*t) u → joined events groups t x u → u ∈ ys) :
    let a := dispatch w H events roster t (C t).frame
    let ps := packets a (C t).levels
    let cap := 6*((2*(ys.length+15*k)).log2+1)
    let call := dials ps a.up a.edge a.old
    (ps.filter fun p => p.src == x).length + (ps.filter fun p => p.dst == x).length ≤ cap ∧
    ∀ peers : List Nat, peers.Nodup →
      (∀ y ∈ peers, call x y = true ∨ call y x = true) → peers.length ≤ cap := by
  intro a ps cap call
  obtain ⟨pair,bound⟩ := accounting w H ids initial events roster trace t x ys finish
  let r := (C t).levels
  let ms := fun i => readyMids (r i) a.edge (a.mids i)
  have once : ∀ i ∈ a.ages, (ms i).Nodup := fun i h => (a.once i h).filter _
  exact ⟨addressedPeak a.ages a.distinct r ms once (fun j _ => pair j) x ys.length k
    (fun j _ => bound j), dialPeak a.ages a.distinct r ms once (fun j _ => pair j)
      x ys.length k (fun j _ => bound j) a.up a.edge a.old⟩

/-- Each offer costs two addressed instructions before delivery losses. -/
theorem outgoing {groups : List Nat → Prop} {W k : Nat}
    (trace : Shared w H W k (physical w H ids initial events D)
      (tags w H ids initial events D) groups ids events
      (fun n => (run w H ids initial events D n).rows))
    (t x : Nat) (listed : x ∈ roster.val) (ys : List Nat)
    (finish : ∀ u, w.live (5*t) u → joined events groups t x u → u ∈ ys) :
    let a := dispatch w H events roster t (C t).frame
    let r := (C t).levels
    let keys := a.ages.filter fun i => ((r i).back x).isSome
    let out := (packets a r).filter (fun p => p.mid == x)
    out = keys.filterMap (fun i => localOffer a.edge x (r i) i) ∧
      2*out.length ≤ 2*keys.length ∧ keys.length ≤ 6*((2*(ys.length+15*k)).log2+1) := by
  intro a r keys out
  have eq := sparsePackets a r x (fun _ _ => listed)
  refine ⟨eq, Nat.mul_le_mul_left 2 ?_, ?_⟩
  · unfold out
    rw [eq]
    exact List.length_filterMap_le _ _
  · exact Nat.le_trans (Nat.le_add_left _ _) (occupied w H ids initial events roster trace
      t x ys finish a.ages a.distinct)

/-- The finite list models parallel execution, not a local address book. -/
def founders (gs : List (List Nat)) : {xs : List Nat // xs.Nodup} :=
  ⟨gs.flatten.eraseDups, erasedUnique _⟩

/-- Even on schedules exceeding the loss budget, each online midpoint runs
exactly its local loop and departed midpoints contribute no attempts. -/
theorem complete (gs : List (List Nat))
    (cover : ∀ x, w.live 0 x → ∃ s ∈ gs, x ∈ s) (t x : Nat) :
    let c := combined w H ids initial events (founders gs) t
    let a := dispatch w H events (founders gs) t c.frame
    let keys := a.ages.filter fun i => ((c.levels i).back x).isSome
    (packets a c.levels).filter (fun p => p.mid == x) =
      if w.live (5*t+3) x then keys.filterMap (fun i => localOffer a.edge x (c.levels i) i)
      else [] := by
  intro c a keys
  split
  · rename_i live
    obtain ⟨s,hs,hx⟩ := cover x (w.earlier (Nat.zero_le _) live)
    exact sparsePackets a c.levels x fun _ _ =>
      List.mem_eraseDups.mpr (List.mem_flatten.mpr ⟨s,hs,hx⟩)
  · rename_i dead
    apply List.filter_eq_nil_iff.mpr
    intro p hp eq
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
    have ch := batchChannels (edge := a.edge) (s := c.levels i)
      (mids := readyMids (c.levels i) a.edge (a.mids i)) (by
        intro m hm y b slot
        have test := Bool.and_eq_true_iff.mp (List.mem_filter.mp hm).2
        rcases slot with h | h
        · simpa [h] using test.1
        · simpa [h] using test.2) p hi
    have e : keep w c.frame (5*t) 3 p.mid p.src := of_decide_eq_true ch.1
    exact dead ((beq_iff_eq.mp eq) ▸ (show w.live (5*t+3) p.mid from e.2.1))

/-- A forward record is an ordinary hop at this very boundary, even during
churn. Only the unit step needs the installed reserve invariant. -/
theorem markLink {groups : List Nat → Prop} {W k : Nat}
    (trace : Shared w H W k (physical w H ids initial events D)
      (tags w H ids initial events D) groups ids events
      (fun n => (run w H ids initial events D n).rows))
    (t j x y m : Nat) (mark : ((C t).levels j).front x = some (y,m)) :
    physical w H ids initial events D (5*t) x y := by
  have eq : physical w H ids initial events D (5*t) = (C t).frame.graph := by
    have e := (within w H ids initial events D t 0 (by decide)).1
    rw [projection w H ids initial events roster t] at e
    exact e
  cases j with
  | zero =>
    have fresh : (C t).levels 0 = seedRows w (5*t)
        (run w H ids initial events D t).rows.front (run w H ids initial events D t).rows.back := by
      rw [projection w H ids initial events roster t]
      cases t <;> rfl
    rw [fresh] at mark
    simp [seedRows, Option.map_eq_some_iff] at mark
    obtain ⟨hx,_,hy,rfl,rfl⟩ := mark
    obtain ⟨parts,p,_⟩ := trace.reserves t
    obtain ⟨s,hs,h⟩ := p.cover x hx
    exact ((p.installed s hs).1.linked x h _ (List.mem_of_mem_head? hy)).1
  | succ j =>
    cases t with
    | zero => contradiction
    | succ t =>
      rw [eq]
      rw [← (sparseInstall w H ids initial events roster t x j).2] at mark
      unfold lookupMark at mark
      obtain ⟨p,h,e⟩ := Option.map_eq_some_iff.mp mark
      cases e
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp
        (List.mem_filter.mp (List.mem_of_find?_eq_some h)).2).2

end Engine
/-- A hop allowance on one ordinary graph, with no passage of time. -/
inductive Within (E : Nat → Nat → Prop) : Nat → Nat → Nat → Prop where
  | here : Within E b x x
  | skip : Within E b x y → Within E (b+1) x y
  | hop : E x y → Within E b y z → Within E (b+1) x z

private theorem binaryRoute {E : Nat → Nat → Prop} {id : Nat → Nat} {n b d : Nat}
    (links : ∀ j, 2^j < n → ∀ i, E (id i) (id (i+2^j)))
    (small : d < n) (fits : d < 2^b) (i : Nat) : Within E b (id i) (id (i+d)) := by
  induction b generalizing i d with
  | zero =>
    simp at fits
    subst d
    exact .here
  | succ b ih =>
    rw [Nat.pow_succ] at fits
    by_cases h : d < 2^b
    · exact .skip (ih small h i)
    · rw [show i+d = i+2^b+(d-2^b) by omega]
      exact .hop (links b (by omega) i) (ih (by omega) (by omega) _)

/-- Read every distance at the same boundary. A level of age j starts
at boundary T-j, so successive hops need not share a seed. -/
theorem quietRoute {id : Nat → Nat} {n T b : Nat} {E : Nat → Nat → Prop}
    (a : Nat → Switch) (rows : Nat → Nat → Slots)
    (unique : ∀ x y, x < y → y < x+n → id x ≠ id y)
    (step : ∀ t j, rows (t+1) (j+1) = (a t).read (rows t) j)
    (seeds : ∀ j, 2^j < n → j ≤ T ∧ Cohort (rows (T-j) 0) id 0 ∧
      ∀ i, ∃ m, (rows (T-j) 0).front (id i) = some (id (i+1),m))
    (ready : ∀ t j, t < T → 2^(T-t+j) < n → j ∈ (a t).ages ∧
      ∀ i, id i ∈ readyMids (rows t j) (a t).edge ((a t).mids j) ∧ (a t).stay (id i) = true)
    (installed : ∀ j, 2^j < n → ∀ x y m, (rows T j).front x = some (y,m) → E x y)
    (bits : n ≤ 2^b) (i d : Nat) (lt : d < n) : Within E b (id i) (id (i+d)) := by
  refine binaryRoute (n := n) ?_ lt (by omega) i
  intro j short x
  obtain ⟨le,base,seed⟩ := seeds j short
  let levels := fun u => rows (T-j+u) u
  have all := quietCoverage levels unique short base seed
  suffices ∃ m, (levels j).front (id x) = some (id (x+2^j),m) by
    obtain ⟨m,h⟩ := this
    unfold levels at h
    rw [Nat.sub_add_cancel le] at h
    exact installed j short _ _ _ h
  refine (all ?_).2 x
  intro u hu
  let t := T-j+u
  have eq : T-t+u = j := by unfold t; omega
  obtain ⟨mem,live⟩ := ready t u (by unfold t; omega) (by rw [eq]; exact short)
  have h := sharedLevel (rows t) (a t).mids (a t).ages (a t).distinct u mem
    (a t).up (a t).stay (a t).edge (a t).old (a t).base
  have e : levels (u+1) = (a t).read (rows t) u := by
    unfold levels
    rw [← Nat.add_assoc, step]
  exact ⟨_,_,_,_,_,_,(a t).once u mem,(a t).during,live,e.trans h⟩

end MeshProtocol.Shortcut
