import MeshProtocol.Splice

namespace MeshProtocol.Splice.CycleRows

variable {α : Type}

/-- An accepted incoming call can create an edge absent from the recipient's
plan. Keep transport separate even on traces exceeding the loss limit. -/
structure Boundary (α : Type) where
  links : α → α → Prop
  front : α → List α
  back : α → List α

namespace Boundary

variable (w : Mesh.World α) (H : Nat) (slots : Nat → Option (α × α))

private def hold (s : Boundary α) (t : Nat) : Nat → α → α → Prop
  | 0 => s.links
  | i+1 => fun x y => hold s t i x y ∧ w.live (t+i+1) x ∧ w.live (t+i+1) y

variable [DecidableEq α]

noncomputable def targets (t : Nat) (E : Nat → α → α → Prop) (s : Boundary α)
    (back : Bool) (row : α → List α) : α → List α :=
  fun x =>
    let old := plan w E t H row x
    match slots (t/5) with
    | none => old
    | some (z,r) => readMail H back x old (notices w E t H s.front s.back z r x)

noncomputable def step (t : Nat) (E : Nat → α → α → Prop) (s : Boundary α) : Boundary α :=
  let f := fun x => targets w H slots t E s false s.front x
  let b := fun x => targets w H slots t E s true s.back x
  let next := cutover w E t f b
  ⟨fun x y => next x y = true, fun x => (f x).filter (next x), fun x => (b x).filter (next x)⟩

variable (init : Boundary α)

/-- Only the first four transitions are needed to compute the fifth. -/
noncomputable def run : Nat → Boundary α
  | 0 => init
  | n+1 =>
    let s := run n
    step w H slots (5*n) (fun j => hold w s (5*n) (j-5*n)) s

noncomputable def trace (j : Nat) := hold w (run w H slots init (j/5)) (5*(j/5)) (j%5)

theorem within (n i : Nat) (hi : i < 5) :
    trace w H slots init (5*n+i) = hold w (run w H slots init n) (5*n) i := by
  unfold trace
  rw [show (5*n+i)/5 = n by omega, show (5*n+i)%5 = i by omega]

theorem quiet (n : Nat) : Quiet w (trace w H slots init) (5*n) := by
  intro i hi x y
  rw [Nat.add_assoc, within w H slots init n (i+1) (by omega), within w H slots init n i (by omega)]
  rfl

private theorem localStep (t : Nat) (E F : Nat → α → α → Prop) (s : Boundary α)
    (first : E t = F t) (last : E (t+4) = F (t+4)) :
    step w H slots t E s = step w H slots t F s := by
  have p : plan w E t H = plan w F t H := by
    funext row x
    exact congrArg (fun G => plan w (fun _ => G) t H row x) first
  have c : cutover w E t = cutover w F t := by
    exact congrArg (fun G => cutover w (fun _ => G) t) last
  simp only [step, targets, notices, p, c]

/-- A single graph trace realizes every switch and both filtered lists.
No bound on departures is required to construct this trace. -/
theorem realizes (n : Nat) :
    run w H slots init (n+1) = step w H slots (5*n) (trace w H slots init) (run w H slots init n) := by
  rw [run]
  apply localStep
  · simpa using (within w H slots init n 0 (by decide)).symm
  · simpa using (within w H slots init n 4 (by decide)).symm

theorem boundary (n : Nat) : trace w H slots init (5*n) = (run w H slots init n).links := by
  exact within w H slots init n 0 (by decide)

variable {w H slots init} {groups : List α → Prop} {W k : Nat}

/-- The schedule separates the two groups before each introduction.
The loss limit is tested on the recursively computed links, not on a
chosen witness graph or on the lists used to request those links. -/
theorem history
    (base : History w (trace w H slots init) H groups slots 0 init.front init.back (together groups))
    (events : ∀ n z r, slots n = some (z,r) → ¬required groups slots n z r ∧
      w.live (5*n+5) z ∧ w.live (5*n+5) r)
    (pos : 0 < W) (budget : w.Budget (trace w H slots init) W k)
    (width : 25*k+1 ≤ H) (n : Nat) :
    History w (trace w H slots init) H groups slots (5*n)
      (run w H slots init n).front (run w H slots init n).back (required groups slots n) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    have eq := boundary w H slots init (n+1)
    rw [realizes, Nat.mul_succ] at eq ⊢
    have q := quiet w H slots init n
    have div : 5*n/5 = n := by omega
    cases e : slots n with
    | none =>
      simp only [required, step, targets, div, e] at eq ⊢
      apply ih.renewStep q (div.symm ▸ e : slots (5*n/5) = none)
      rw [eq]
      intros; rfl
    | some p =>
      obtain ⟨z,r⟩ := p
      obtain ⟨sep,hz,hr⟩ := events n z r e
      simp only [required, step, targets, div, e] at eq ⊢
      apply ih.spliceStep pos budget width q (show slots (5*n/5) = some (z,r) by rw [div,e]) sep hz hr
      rw [eq]
      intros; rfl

/-- Count partners using the actual pre-filter plans. In particular a caller
leaving at cutover is still charged, even on an unrelated renewing cycle. -/
theorem decisionPeak
    (base : History w (trace w H slots init) H groups slots 0 init.front init.back (together groups))
    (events : ∀ n z r, slots n = some (z,r) → ¬required groups slots n z r ∧
      w.live (5*n+5) z ∧ w.live (5*n+5) r)
    (pos : 0 < W) (budget : w.Budget (trace w H slots init) W k)
    (width : 25*k+1 ≤ H) (n : Nat) (x : α) (hx : w.live (5*n+4) x)
    (partners : List α) (nd : partners.Nodup) :
    let s := run w H slots init n
    let select := targets w H slots (5*n) (trace w H slots init) s
    let wants := fun u v => v ∈ select false s.front u ∨ v ∈ select true s.back u
    (∀ y ∈ partners, wants x y ∨ (w.live (5*n+4) y ∧ wants y x)) →
      partners.length ≤ 2*H := by
  classical
  intro s select wants source
  let live := fun y => decide (w.live (5*n+4) y)
  refine partnerPeak (alive := live) (f := select false s.front) (b := select true s.back)
    (x := x) ?_ (decide_eq_true hx) partners nd ?_
  case refine_2 =>
    intro y hy
    exact (source y hy).imp_right fun h => ⟨decide_eq_true h.1, h.2⟩
  obtain ⟨parts, p, eq⟩ := (history base events pos budget width n).reserves pos budget width rfl
  have q := quiet w H slots init n
  have still : ∀ y, live y = true → w.live (5*n+4) y := fun _ h => of_decide_eq_true h
  intro y hy
  obtain ⟨d, hd, yd⟩ := p.cover y (w.earlier (by omega) (still y hy))
  obtain ⟨a, ar, edges⟩ := p.installed d hd
  have div : 5*n/5 = n := by omega
  cases e : slots n with
  | none =>
    unfold select targets
    simp only [div, e]
    exact ⟨d, yd, a.unique, a.frozenPlans ar pos budget width rfl
      (fun i hi => w.earlier (by omega) (still i hi))⟩
  | some pair =>
    obtain ⟨z,r⟩ := pair
    obtain ⟨diff,hz,hr⟩ := events n z r e
    have lz := w.earlier (show 5*n ≤ 5*n+5 by omega) hz
    have lr := w.earlier (show 5*n ≤ 5*n+5 by omega) hr
    obtain ⟨l,hl,zl⟩ := p.cover z lz
    obtain ⟨j,hj,rj⟩ := p.cover r lr
    obtain ⟨u,au,left⟩ := atIntroducer (p.installed l hl) zl
    obtain ⟨v,av,right⟩ := atIntroducer (p.installed j hj) rj
    let m := (u ++ [z]) ++ (v ++ [r])
    have unique : m.Nodup := by
      refine List.nodup_append.mpr ⟨au.1.unique, av.1.unique, ?_⟩
      rintro i hi b hb rfl
      have same := p.separate l hl j hj i ((left i).mp hi) ((right i).mp hb)
      exact diff ((eq z r lz lr).mp ⟨l,hl,zl,same.symm ▸ rj⟩)
    have recv := p.notices_exact q z r
    unfold select targets
    simp only [div, e]
    by_cases mem : y ∈ m
    · refine ⟨m, mem, unique, mergedPlans au.1 au.2.1 av.1 av.2.1 ?_ unique pos budget q
        width rfl hz hr still _ recv⟩
      intro i hi
      exact (List.mem_append.mp hi).elim (au.2.2 i) (av.2.2 i)
    have away : z ∉ d ∧ r ∉ d := by
      constructor
      · intro zd
        exact mem (List.mem_append.mpr (.inl ((left y).mpr (p.separate d hd l hl z zd zl ▸ yd))))
      · intro rd
        exact mem (List.mem_append.mpr (.inr ((right y).mpr (p.separate d hd j hj r rd rj ▸ yd))))
    refine ⟨d, yd, a.unique, ?_⟩
    intro pre i post cut li
    have hi : i ∈ d := by rw [cut]; simp
    dsimp only [s]
    rw [a.emptyInbox ar edges q _ (by
      rintro b hb packet (h | h)
      · exact away.1 (h.1 ▸ hb)
      · exact away.2 (h.1 ▸ hb)) _ recv i hi]
    exact a.frozenPlans ar pos budget width rfl (alive := live)
      (fun b h => w.earlier (by omega) (still b h)) pre i post cut li

/-- No terminal horizon: the latest switch already counts at its own snapshot. -/
theorem continuous
    (base : History w (trace w H slots init) H groups slots 0 init.front init.back (together groups))
    (events : ∀ n z r, slots n = some (z,r) → ¬required groups slots n z r ∧
      w.live (5*n+5) z ∧ w.live (5*n+5) r)
    (pos : 0 < W) (budget : w.Budget (trace w H slots init) W k)
    (width : 25*k+1 ≤ H) (s : Nat) (x y : α) (hx : w.live s x) (hy : w.live s y)
    (joined : required groups slots (s/5) x y) : Mesh.Path (trace w H slots init s) x y := by
  have h := history base events pos budget width (s/5)
  have t : 5*(s/5)+s%5 = s := by omega
  simpa only [t] using h.paths pos budget width (quiet w H slots init (s/5)).hold
    (s%5) (by omega) x y (by rwa [t]) (by rwa [t]) joined

/-- Each device reads its own founding roster in a common ID order. -/
def seed (links : α → α → Prop) (ids : α → List α) : Boundary α :=
  ⟨links, fun x => foundingRow x (ids x), fun x => foundingRow x (ids x).reverse⟩

open Classical in
/-- Even outside the loss budget, a receiver can implement collection by
reading its own rows in order and skipping missing transmissions. An extra
link from an unsolicited call need not appear in those rows. -/
theorem localCollection {links : α → α → Prop} {ids : α → List α}
    (cover : ∀ x, w.live 0 x → ∃ s, groups s ∧ x ∈ s)
    (cliques : ∀ s, groups s → s.Nodup ∧ s.length ≤ H+1 ∧
      ∀ x ∈ s, w.live 0 x ∧ ids x = s ∧ ∀ y, links x y ↔ y ∈ s ∧ y ≠ x)
    (online : ∀ x y, links x y → w.live 0 x)
    (slots : Nat → Option (α × α)) (n i : Nat) (hi : i < 4)
    (boxes : α → List (Packet α)) (y : α) (hy : w.live (5*n+i+1) y) :
    let s := run w H slots (seed links ids) n
    let E := trace w H slots (seed links ids)
    collect (fun x => decide (w.live (5*n+i+1) x)) s.front s.back boxes y =
      (((y :: (s.front y ++ s.back y)).filter fun x =>
        decide (w.live (5*n+i+1) x ∧ (x = y ∨ E (5*n+i) y x))).flatMap boxes).eraseDups := by
  classical
  intro s E
  have sound : ∀ x, x ∈ s.front y ∨ x ∈ s.back y → E (5*n) y x := by
    intro x h
    unfold E
    rw [boundary]
    cases n with
    | zero =>
      have a := Partition.founding (w := w) (E := fun _ => links) ids (Nat.le_refl H)
        cover cliques online
      obtain ⟨l,hl,m⟩ := a.cover y (w.earlier (by omega) hy)
      exact ((a.installed l hl).2.2 y m x).mpr h
    | succ n =>
      rcases h with h | h <;> exact (List.mem_filter.mp h).2
  simp only [collect, hy, decide_true, ite_true]
  congr 2
  apply List.filter_congr
  intro x mem
  simp only [List.mem_cons, List.mem_append] at mem
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  refine ⟨fun hx => ⟨hx, mem.imp_right fun h => ?_⟩, And.left⟩
  exact (quiet w H slots (seed links ids) n).hold.untilSwitch (sound x h) i
    (by omega) (w.earlier (by omega) hy) (w.earlier (by omega) hx)

/-- From cliques and globally sequential round events, without supplying a
history or an epoch schedule. The same trace pays for every loss window. -/
theorem sequentialPaths {links : α → α → Prop} {ids : α → List α}
    {starts : Nat → Option (α × α)}
    (cover : ∀ x, w.live 0 x → ∃ s, groups s ∧ x ∈ s)
    (cliques : ∀ s, groups s → s.Nodup ∧ s.length ≤ H+1 ∧
      ∀ x ∈ s, w.live 0 x ∧ ids x = s ∧ ∀ y, links x y ↔ y ∈ s ∧ y ≠ x)
    (online : ∀ x y, links x y → w.live 0 x)
    (seq : Sequential starts)
    (guarded : ∀ c z r, starts c = some (z,r) → w.live (c+9) z ∧ w.live (c+9) r ∧
      ∀ i, c ≤ i → i < c+9 → w.channel i z r ∧ w.channel i r z)
    (distinct : ∀ c z r, starts c = some (z,r) →
      ¬required groups (assign starts) ((c+4)/5) z r)
    (pos : 0 < W) (budget : w.Budget (trace w H (assign starts) (seed links ids)) W k)
    (width : 25*k+1 ≤ H) :
    let E := trace w H (assign starts) (seed links ids)
    (∀ x y, together groups x y → ∀ s, w.live s x → w.live s y → Mesh.Path (E s) x y) ∧
    ∀ c z r, starts c = some (z,r) → ∀ x y,
      required groups (assign starts) ((c+4)/5) x z →
      required groups (assign starts) ((c+4)/5) y r →
      ∃ a, c ≤ a ∧ a ≤ c+9 ∧ ∀ s, a ≤ s → w.live s x → w.live s y → Mesh.Path (E s) x y := by
  let init := seed links ids
  have base : History w (trace w H (assign starts) init) H groups (assign starts)
      0 init.front init.back (together groups) := by
    have zero : trace w H (assign starts) init 0 = links := boundary w H (assign starts) init 0
    apply History.start ids cover
    · rw [zero]; exact cliques
    · rw [zero]; exact online
  have events : ∀ n z r, assign starts n = some (z,r) →
      ¬required groups (assign starts) n z r ∧ w.live (5*n+5) z ∧ w.live (5*n+5) r := by
    intro n z r slot
    obtain ⟨hz,hr,_⟩ := assignedProtection seq guarded slot
    obtain ⟨c,ev,eq⟩ := (assigned seq).mp slot
    rw [Nat.mul_comm 5 n]
    exact ⟨eq ▸ distinct c z r ev,hz,hr⟩
  have paths := continuous base events pos budget width
  constructor
  · intro x y pair s hx hy
    exact paths s x y hx hy (required_mono (i := 0) (Nat.zero_le _) pair)
  · intro c z r ev x y left right
    obtain ⟨lo,_,hi,_⟩ := phaseBounds c
    refine ⟨aligned c+5, by omega, hi, ?_⟩
    intro s after hx hy
    apply paths s x y hx hy
    apply required_mono (i := (c+4)/5+1) (by unfold aligned at after; omega)
    rw [required, (assigned seq).mpr ⟨c,ev,rfl⟩]
    exact Or.inr (Or.inl ⟨left,right⟩)

namespace Batch

variable (events : Nat → List (α × α))

def joined (groups : List α → Prop) : Nat → α → α → Prop
  | 0 => together groups
  | n+1 => batchRelation (joined groups n) (events n)

variable (w H init)

open Classical in
noncomputable def step (t : Nat) (E : Nat → α → α → Prop) (s : Boundary α)
    (pairs : List (α × α)) : Boundary α :=
  let mail := collect (fun x => decide (w.live (t+4) x)) s.front s.back
    (collect (fun x => decide (w.live (t+3) x)) s.front s.back
      (receipts w E t H s.front s.back pairs))
  let f := fun x => readMail H false x (plan w E t H s.front x) (mail x)
  let b := fun x => readMail H true x (plan w E t H s.back x) (mail x)
  let link := cutover w E t f b
  ⟨fun x y => link x y = true, fun x => (f x).filter (link x), fun x => (b x).filter (link x)⟩

noncomputable def run : Nat → Boundary α
  | 0 => init
  | n+1 =>
    let s := run n
    step w H (5*n) (fun j => hold w s (5*n) (j-5*n)) s (events n)

noncomputable def graph (j : Nat) := hold w (run w H (events := events) init (j/5)) (5*(j/5)) (j%5)

theorem inside (n i : Nat) (hi : i < 5) :
    graph w H (events := events) init (5*n+i) = hold w (run w H (events := events) init n) (5*n) i := by
  unfold graph
  rw [show (5*n+i)/5 = n by omega, show (5*n+i)%5 = i by omega]

theorem retained (n : Nat) : Quiet w (graph w H (events := events) init) (5*n) := by
  intro i hi x y
  rw [Nat.add_assoc, inside w H (events := events) init n (i+1) (by omega), inside w H (events := events) init n i (by omega)]
  rfl

theorem transition (n : Nat) :
    run w H (events := events) init (n+1) = step w H (5*n) (graph w H (events := events) init)
      (run w H (events := events) init n) (events n) := by
  let E := fun j => hold w (run w H (events := events) init n) (5*n) (j-5*n)
  let F := graph w H (events := events) init
  have first : E (5*n) = F (5*n) := by
    simpa [E,F] using (inside w H (events := events) init n 0 (by decide)).symm
  have last : E (5*n+4) = F (5*n+4) := by
    simpa [E,F] using (inside w H (events := events) init n 4 (by decide)).symm
  have p : plan w E (5*n) H = plan w F (5*n) H := by
    funext row x
    exact congrArg (fun G => plan w (fun _ => G) (5*n) H row x) first
  have c : cutover w E (5*n) = cutover w F (5*n) :=
    congrArg (fun G => cutover w (fun _ => G) (5*n)) last
  change step w H (5*n) E _ _ = step w H (5*n) F _ _
  have mail : receipts w E (5*n) H = receipts w F (5*n) H := by
    funext row rev pairs x
    simp only [receipts, p]
  simp only [step, mail, p, c]

variable {w H events init}

noncomputable def selectiveStep (sliced : Bool) (w : Mesh.World α) (H k t : Nat)
    (E : Nat → α → α → Prop) (s : Boundary α) (pairs : List (α × α)) : Boundary α :=
  let mail := if sliced then slicedNotices w E t H (H-10*k) k s.front s.back pairs
    else selectiveNotices w E t H k s.front s.back pairs
  let f := fun x => readMail H false x (plan w E t H s.front x) (mail x)
  let b := fun x => readMail H true x (plan w E t H s.back x) (mail x)
  let link := cutover w E t f b
  ⟨fun x y => link x y = true, fun x => (f x).filter (link x), fun x => (b x).filter (link x)⟩

open Classical in
/-- Both endpoints use the same decisions as with unrestricted repeats.
The entire next state agrees, including links not requested by both endpoints. -/
theorem selectiveStep_eq (sliced : Bool) {t : Nat} {E : Nat → α → α → Prop} {s : Boundary α}
    {parts : List α → Prop} (part : Partition w E t H (H-10*k) s.front s.back parts)
    {rel : α → α → Prop}
    (history : ∀ x y, w.live t x → w.live t y → (together parts x y ↔ rel x y))
    {pairs : List (α × α)} (sep : pairs.Pairwise (independent rel))
    (valid : ∀ z r, (z,r) ∈ pairs → ¬rel z r ∧ w.live (t+5) z ∧ w.live (t+5) r)
    (pos : 0 < W) (budget : w.Budget E W k) (q : Quiet w E t) (width : 25*k+1 ≤ H) :
    selectiveStep sliced w H k t E s pairs = step w H t E s pairs := by
  let full := collect (fun x => decide (w.live (t+4) x)) s.front s.back
    (collect (fun x => decide (w.live (t+3) x)) s.front s.back
      (receipts w E t H s.front s.back pairs))
  let small := if sliced then slicedNotices w E t H (H-10*k) k s.front s.back pairs
    else selectiveNotices w E t H k s.front s.back pairs
  let choose := fun dir row (mail : α → List (Packet α)) x =>
    readMail H dir x (plan w E t H row x) (mail x)
  have same : ∀ x, choose false s.front small x = choose false s.front full x ∧
      choose true s.back small x = choose true s.back full x := by
    intro x
    by_cases hx : w.live (t+4) x
    · exact part.selectiveDecisions sliced history sep valid pos budget q width rfl x hx
    · cases sliced <;> simp [choose, small, full, selectiveNotices, selectiveBoxes,
        slicedNotices, slicedBoxes, collect, hx]
  have f := funext fun x => (same x).1
  have b := funext fun x => (same x).2
  let install := fun (u v : α → List α) =>
    let link := cutover w E t u v
    Boundary.mk (fun x y => link x y = true) (fun x => (u x).filter (link x))
      (fun x => (v x).filter (link x))
  exact (congrArg (fun u => install u (choose true s.back small)) f).trans
    (congrArg (install (choose false s.front full)) b)

/-- The survivor cycles are proof witnesses only. Every batch, including an
empty batch, reads the installed rows left by the preceding switch. -/
theorem reserves {links : α → α → Prop} {ids : α → List α}
    (cover : ∀ x, w.live 0 x → ∃ s, groups s ∧ x ∈ s)
    (base : ∀ s, groups s → s.Nodup ∧ s.length ≤ H+1 ∧
      ∀ x ∈ s, w.live 0 x ∧ ids x = s ∧ ∀ y, links x y ↔ y ∈ s ∧ y ≠ x)
    (online : ∀ x y, links x y → w.live 0 x)
    (sep : ∀ n, (events n).Pairwise (independent (joined events groups n)))
    (valid : ∀ n z r, (z,r) ∈ events n → ¬joined events groups n z r ∧
      w.live (5*n+5) z ∧ w.live (5*n+5) r)
    (pos : 0 < W) (budget : w.Budget (graph w H (events := events) (seed links ids)) W k)
    (width : 25*k+1 ≤ H) (n : Nat) :
    let s := run w H (events := events) (seed links ids) n
    ∃ parts, Partition w (graph w H (events := events) (seed links ids)) (5*n) H (H-10*k)
      s.front s.back parts ∧ ∀ x y, w.live (5*n) x → w.live (5*n) y →
        (together parts x y ↔ joined events groups n x y) := by
  induction n with
  | zero =>
    exact ⟨groups,Partition.founding (E := graph w H (events := events) (seed links ids)) ids
      (Nat.sub_le _ _) cover base online,fun _ _ _ _ => Iff.rfl⟩
  | succ n ih =>
    obtain ⟨parts,a,hist⟩ := ih
    have eq : graph w H (events := events) (seed links ids) (5*n+5) =
        (run w H (events := events) (seed links ids) (n+1)).links := by
      rw [← Nat.mul_succ]
      exact inside w H (events := events) (seed links ids) (n+1) 0 (by decide)
    rw [transition] at eq
    rw [Nat.mul_succ,transition,joined]
    exact a.assemble hist (sep n) (valid n) (a.concurrentBands hist (sep n) (valid n)
      pos budget (retained w H (events := events) (seed links ids) n) width rfl
      (fun x y => by rw [eq]; rfl))

/-- All pairs from completed batches have simultaneous paths, including
while other networks merge or previous introducers depart. -/
theorem continuous {links : α → α → Prop} {ids : α → List α}
    (cover : ∀ x, w.live 0 x → ∃ s, groups s ∧ x ∈ s)
    (base : ∀ s, groups s → s.Nodup ∧ s.length ≤ H+1 ∧
      ∀ x ∈ s, w.live 0 x ∧ ids x = s ∧ ∀ y, links x y ↔ y ∈ s ∧ y ≠ x)
    (online : ∀ x y, links x y → w.live 0 x)
    (sep : ∀ n, (events n).Pairwise (independent (joined events groups n)))
    (valid : ∀ n z r, (z,r) ∈ events n → ¬joined events groups n z r ∧
      w.live (5*n+5) z ∧ w.live (5*n+5) r)
    (pos : 0 < W) (budget : w.Budget (graph w H (seed links ids) events) W k)
    (width : 25*k+1 ≤ H) (s : Nat) (x y : α) (hx : w.live s x) (hy : w.live s y)
    (pair : joined events groups (s/5) x y) :
    Mesh.Path (graph w H (seed links ids) events s) x y := by
  obtain ⟨parts,a,hist⟩ := reserves cover base online sep valid pos budget width (s/5)
  obtain ⟨d,hd,xd,yd⟩ := (hist x y (w.earlier (by omega) hx) (w.earlier (by omega) hy)).mpr pair
  obtain ⟨i,u,rfl⟩ := List.mem_iff_getElem.mp xd
  obtain ⟨j,v,rfl⟩ := List.mem_iff_getElem.mp yd
  have wide : s%5*k < H-10*k := by
    have := Nat.mul_le_mul_right k (show s%5 ≤ 4 by omega)
    omega
  have paths := (a.installed d hd).1.spanPaths pos budget
    (retained w H (seed links ids) events (s/5)).hold (s%5) (by omega) wide
  rw [show 5*(s/5)+s%5 = s by omega] at paths
  by_cases le : i ≤ j
  · exact (paths i j u v le hx hy).1
  exact (paths j i v u (by omega) hy hx).2

section
variable (starts : Nat → List (α × α))
omit [DecidableEq α]

/-- Group channels by their first usable boundary. Only the five most
recent rounds can contribute, including the boundary itself. -/
def schedule (n : Nat) :=
  ((List.range 5).filter (fun i => i ≤ 5*n)).flatMap (fun i => starts (5*n-i))

theorem scheduled {n : Nat} {p : α × α} : p ∈ schedule starts n ↔
    ∃ c, p ∈ starts c ∧ (c+4)/5 = n := by
  simp only [schedule, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨hi,le⟩,hp⟩
    exact ⟨_,hp,by omega⟩
  · rintro ⟨c,hp,e⟩
    exact ⟨5*n-c,⟨by omega,by omega⟩,by rwa [show 5*n-(5*n-c) = c by omega]⟩

theorem persists {a b : Nat} (le : a ≤ b) {x y : α}
    (h : joined events groups a x y) : joined events groups b x y := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

/-- At the time of any start in a batch, all earlier batches already
belong to the external history of introductions (not necessarily installed). -/
theorem prior {n c : Nat} (lt : 5*n < c+5) {x y : α}
    (h : joined (schedule starts) groups n x y) : joined starts groups c x y := by
  induction n generalizing c x y with
  | zero => exact persists (Nat.zero_le c) h
  | succ n ih =>
    rcases h with old | ⟨p,hp,a,b⟩
    · exact ih (by omega) old
    obtain ⟨d,hd,e⟩ := (scheduled starts).mp hp
    apply persists (a := d+1) (by omega)
    exact Or.inr ⟨p,hd,a.imp (ih (by omega)) (ih (by omega)),
      b.imp (ih (by omega)) (ih (by omega))⟩

/-- Overlapping introductions must involve different networks. History
here counts starts immediately, independently of any protocol actions. -/
structure Sequential (groups : List α → Prop) (w : Mesh.World α) : Prop where
  same : ∀ c, (starts c).Pairwise (independent (joined starts groups c))
  overlap : ∀ c d, c < d → d < c+9 → ∀ p ∈ starts c, ∀ q ∈ starts d,
    independent (joined starts groups c) q p
  fresh : ∀ c z r, (z,r) ∈ starts c → ¬joined starts groups c z r
  protectedThrough : ∀ c z r, (z,r) ∈ starts c → w.live (c+9) z ∧ w.live (c+9) r

variable {starts}

theorem Sequential.separate (a : Sequential starts groups w) (n : Nat) :
    (schedule starts n).Pairwise (independent (joined (schedule starts) groups n)) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i hi
    simp at hi
    apply List.Pairwise.imp _ (a.same (5*n-i))
    intro p q sep x hx y hy rel
    exact sep x hx y hy (prior starts (by omega) rel)
  · apply List.pairwise_filter.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j hi hj lt li lj q hq p hp x hx y hy rel
    simp at hi hj li lj
    exact a.overlap (5*n-j) (5*n-i) (by omega) (by omega) p hp q hq x hx y hy
      (prior starts (by omega) rel)

theorem Sequential.valid (a : Sequential starts groups w) (n : Nat) (z r : α)
    (h : (z,r) ∈ schedule starts n) : ¬joined (schedule starts) groups n z r ∧
      w.live (5*n+5) z ∧ w.live (5*n+5) r := by
  obtain ⟨c,hc,e⟩ := (scheduled starts).mp h
  obtain ⟨u,v⟩ := a.protectedThrough c z r hc
  exact ⟨fun rel => a.fresh c z r hc (prior starts (by omega) rel),
    w.earlier (by omega) u,w.earlier (by omega) v⟩

/-- A start may have unrelated pending channels nearby in time. Trace the
last introduction involving this endpoint, not the last global start. -/
theorem Sequential.side (a : Sequential starts groups w) (c : Nat) (p : α × α)
    (hp : p ∈ starts c) (z : α) (hz : z ∈ [p.1,p.2]) (x : α)
    (rel : joined starts groups c x z) : joined (schedule starts) groups ((c+4)/5) x z := by
  induction c using Nat.strongRecOn generalizing p z x with
  | ind c ih =>
    suffices ∀ d ≤ c, joined starts groups d x z →
        joined (schedule starts) groups ((c+4)/5) x z from this c (by omega) rel
    intro d
    induction d with
    | zero => exact fun _ h => persists (Nat.zero_le _) h
    | succ d prev =>
      intro le h
      rcases h with old | ⟨q,hq,u,v⟩
      · exact prev (by omega) old
      have gap : d+9 ≤ c := by
        apply Nat.le_of_not_gt
        intro bad
        have sep := a.overlap d c (by omega) (by omega) q hq p hp z hz
        exact v.elim (sep q.1 (by simp)) (sep q.2 (by simp))
      apply persists (a := (d+4)/5+1) (by omega)
      have lift : ∀ y, joined starts groups d y q.1 ∨ joined starts groups d y q.2 →
          joined (schedule starts) groups ((d+4)/5) y q.1 ∨
          joined (schedule starts) groups ((d+4)/5) y q.2 := fun y =>
        Or.imp (ih d (by omega) q hq q.1 (by simp) y) (ih d (by omega) q hq q.2 (by simp) y)
      exact Or.inr ⟨q,(scheduled starts).mpr ⟨d,hq,rfl⟩,lift x u,lift z v⟩

end

namespace Selective

variable (sliced : Bool)

variable (w : Mesh.World α) (H k : Nat) (init : Boundary α) (events : Nat → List (α × α))

noncomputable def states : Nat → Boundary α
  | 0 => init
  | n+1 =>
    let s := states n
    selectiveStep sliced w H k (5*n) (fun j => hold w s (5*n) (j-5*n)) s (events n)

noncomputable def linksAt (j : Nat) :=
  hold w (states sliced w H k init events (j/5)) (5*(j/5)) (j%5)

private theorem atPhase (n i : Nat) (hi : i < 5) :
    linksAt sliced w H k init events (5*n+i) = hold w (states sliced w H k init events n) (5*n) i := by
  unfold linksAt
  rw [show (5*n+i)/5 = n by omega, show (5*n+i)%5 = i by omega]

private theorem quietAt (n : Nat) : Quiet w (linksAt sliced w H k init events) (5*n) := by
  intro i hi x y
  rw [Nat.add_assoc, atPhase sliced w H k init events n (i+1) (by omega),
    atPhase sliced w H k init events n i (by omega)]
  rfl

private theorem advance (n : Nat) :
    states sliced w H k init events (n+1) = selectiveStep sliced w H k (5*n) (linksAt sliced w H k init events)
      (states sliced w H k init events n) (events n) := by
  let E := fun j => hold w (states sliced w H k init events n) (5*n) (j-5*n)
  let F := linksAt sliced w H k init events
  have first : E (5*n) = F (5*n) := by
    simpa [E,F] using (atPhase sliced w H k init events n 0 (by decide)).symm
  have last : E (5*n+4) = F (5*n+4) := by
    simpa [E,F] using (atPhase sliced w H k init events n 4 (by decide)).symm
  have p : plan w E (5*n) H = plan w F (5*n) H := by
    funext row x
    exact congrArg (fun G => plan w (fun _ => G) (5*n) H row x) first
  have c : cutover w E (5*n) = cutover w F (5*n) :=
    congrArg (fun G => cutover w (fun _ => G) (5*n)) last
  change selectiveStep sliced w H k (5*n) E _ _ = selectiveStep sliced w H k (5*n) F _ _
  have mail : receipts w E (5*n) H = receipts w F (5*n) H := by
    funext row rev pairs x
    simp only [receipts, p]
  simp only [selectiveStep, selectiveNotices, slicedNotices, mail, p, c]

variable {w H k init events}

/-- The budget is tested only on the selective execution. At each boundary
its own installed rows justify replacing the next switch, not conversely. -/
theorem invariant {links : α → α → Prop} {ids : α → List α}
    (cover : ∀ x, w.live 0 x → ∃ s, groups s ∧ x ∈ s)
    (base : ∀ s, groups s → s.Nodup ∧ s.length ≤ H+1 ∧
      ∀ x ∈ s, w.live 0 x ∧ ids x = s ∧ ∀ y, links x y ↔ y ∈ s ∧ y ≠ x)
    (online : ∀ x y, links x y → w.live 0 x)
    (sep : ∀ n, (events n).Pairwise (independent (joined events groups n)))
    (valid : ∀ n z r, (z,r) ∈ events n → ¬joined events groups n z r ∧
      w.live (5*n+5) z ∧ w.live (5*n+5) r)
    (pos : 0 < W) (budget : w.Budget (linksAt sliced w H k (seed links ids) events) W k)
    (width : 25*k+1 ≤ H) (n : Nat) :
    let s := states sliced w H k (seed links ids) events n
    ∃ parts, Partition w (linksAt sliced w H k (seed links ids) events) (5*n) H (H-10*k)
      s.front s.back parts ∧ ∀ x y, w.live (5*n) x → w.live (5*n) y →
        (together parts x y ↔ joined events groups n x y) := by
  induction n with
  | zero =>
    exact ⟨groups,Partition.founding (E := linksAt sliced w H k (seed links ids) events) ids
      (Nat.sub_le _ _) cover base online,fun _ _ _ _ => Iff.rfl⟩
  | succ n ih =>
    obtain ⟨parts,a,hist⟩ := ih
    have q := quietAt sliced w H k (seed links ids) events n
    have next := (advance sliced w H k (seed links ids) events n).trans
      (selectiveStep_eq sliced a hist (sep n) (valid n) pos budget q width)
    have eq : linksAt sliced w H k (seed links ids) events (5*n+5) =
        (states sliced w H k (seed links ids) events (n+1)).links := by
      rw [← Nat.mul_succ]
      exact atPhase sliced w H k (seed links ids) events (n+1) 0 (by decide)
    rw [next] at eq
    rw [Nat.mul_succ,next,joined]
    exact a.assemble hist (sep n) (valid n) (a.concurrentBands hist (sep n) (valid n)
      pos budget q width rfl (fun x y => by rw [eq]; rfl))

section
variable {starts : Nat → List (α × α)} {links : α → α → Prop} {ids : α → List α}
    (a : Sequential starts groups w)
    (cover : ∀ x, w.live 0 x → ∃ s, groups s ∧ x ∈ s)
    (base : ∀ s, groups s → s.Nodup ∧ s.length ≤ H+1 ∧
      ∀ x ∈ s, w.live 0 x ∧ ids x = s ∧ ∀ y, links x y ↔ y ∈ s ∧ y ≠ x)
    (online : ∀ x y, links x y → w.live 0 x)
    (pos : 0 < W) (budget : w.Budget (linksAt sliced w H k (seed links ids) (schedule starts)) W k)
    (width : 25*k+1 ≤ H)
/-- Count both prefix occurrences even when they describe the same peers. -/
def repeatIDs (copies : List (α × Packet α)) :=
  (copies.map fun c => 1 + c.2.2.1.length + c.2.2.2.length).sum

omit [DecidableEq α] in
private theorem volume (copies : List (α × Packet α))
    (cap : ∀ c ∈ copies, c.2.2.1.length ≤ H ∧ c.2.2.2.length ≤ H) :
    repeatIDs copies ≤ copies.length * (2*H+1) := by
  induction copies with
  | nil => simp [repeatIDs]
  | cons c cs ih =>
    have first := cap c (by simp)
    have rest := ih (fun d hd => cap d (by simp [hd]))
    simp only [repeatIDs, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

omit [DecidableEq α] in
private theorem smallerTraffic {l r : List (α × Packet α)} (sub : l.Sublist r) :
    repeatIDs l ≤ repeatIDs r := by
  unfold repeatIDs
  induction sub <;> simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] <;> omega

omit [DecidableEq α] in
private theorem fewerAttempts (peers : List α) (small big : α → List (Packet α))
    (sub : ∀ x ∈ peers, (small x).Sublist (big x)) :
    (attempts peers small).Sublist (attempts peers big) := by
  unfold attempts
  induction peers with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact ((sub x (by simp)).map _).append (ih (fun z hz => sub z (by simp [hz])))

include a cover base online pos budget width

open Classical in
-- Counts whole-neighborhood repeats, not destination slices.
theorem repeatTraffic (n : Nat) (y : α) (hy : w.live (5*n+3) y) :
    let E := linksAt sliced w H k (seed links ids) (schedule starts)
    let s := states sliced w H k (seed links ids) (schedule starts) n
    let alive := fun x => decide (w.live (5*n+3) x)
    let peers := (s.front y ++ s.back y).eraseDups.filter alive
    let queue := incoming alive s.front s.back (fun x z => if selected k s.front s.back x z then
      receipts w E (5*n) H s.front s.back (schedule starts n) x else [])
    let copies := attempts peers queue
    let sent := attempts peers (fun _ => queue y)
    (∀ x, x ∈ peers ↔ E (5*n+3) x y) ∧ copies.length ≤ 2*(4*k+1) ∧
      repeatIDs copies ≤ 2*(4*k+1)*(2*H+1) ∧ sent.length ≤ 2*H ∧
      repeatIDs sent ≤ 2*H*(2*H+1) ∧
      repeatIDs copies + repeatIDs sent ≤ (2*H+8*k+1)*(2*H+1) := by
  intro E s alive peers queue copies sent
  obtain ⟨_,part,hist⟩ := invariant sliced cover base online a.separate a.valid pos budget width n
  obtain ⟨channels,degree,one,total⟩ := part.attemptPeak hist (a.separate n)
    (fun z r ev => (a.valid n z r ev).1) (quietAt sliced w H k _ _ n) k y hy
  change peers.length ≤ 2*H at degree
  change (queue y).length ≤ 1 at one
  change (queue y).length + copies.length ≤ 2*(4*k+1) at total
  have size (source : α → α) := volume (H := H) (attempts peers (fun z => queue (source z))) (by
    rintro ⟨x,p⟩ hp
    simp only [attempts, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hp
    obtain ⟨z,_,v,got,rfl,rfl⟩ := hp
    unfold queue incoming at got
    split at got <;> simp at got
    obtain ⟨u,_,_,msg⟩ := got
    simp only [receipts, List.mem_flatMap, List.mem_append] at msg
    obtain ⟨⟨l,r⟩,_,msg⟩ := msg
    rcases msg with msg | msg <;> unfold tagged at msg <;> split at msg <;> simp at msg
    all_goals subst v; exact ⟨List.length_take_le .., List.length_take_le ..⟩)
  have count : copies.length ≤ 2*(4*k+1) := by omega
  have out : sent.length = peers.length * (queue y).length := by
    simp [sent, attempts, List.length_flatMap, List.map_const']
  have limits : sent.length ≤ 2*H ∧ copies.length + sent.length ≤ 2*H+8*k+1 := by
    rcases Nat.eq_zero_or_pos (queue y).length with e | e
    · rw [e,Nat.mul_zero] at out; omega
    · rw [show (queue y).length = 1 by omega,Nat.mul_one] at out; omega
  refine ⟨channels,count,Nat.le_trans (size id) (Nat.mul_le_mul_right _ count),limits.1,
    Nat.le_trans (size (fun _ => y)) (Nat.mul_le_mul_right _ limits.1), ?_⟩
  apply Nat.le_trans (Nat.add_le_add (size id) (size (fun _ => y)))
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ limits.2

open Classical in
/-- Pre-exit outgoing traffic in the repeat round. Each copy is labelled
with its sender; repeated payloads to different destinations count separately. -/
theorem sliceTraffic (n : Nat) (y : α) (hy : w.live (5*n+3) y) :
    let E := linksAt sliced w H k (seed links ids) (schedule starts)
    let s := states sliced w H k (seed links ids) (schedule starts) n
    let alive := fun x => decide (w.live (5*n+3) x)
    let peers := (s.front y ++ s.back y).eraseDups.filter alive
    let queue := incoming alive s.front s.back (fun x z =>
      (receipts w E (5*n) H s.front s.back (schedule starts n) x).map
        fun p => (p, instruction k (s.front x) (s.back x) z)) y
    let sent := peers.flatMap fun v => queue.flatMap fun item =>
      match item.2 with
      | none => []
      | some (dir,j) => if v ∈ repeatSlice (H-10*k) k j (if dir then s.front y else s.back y)
          then [item.1] else []
    (∀ x, x ∈ peers ↔ E (5*n+3) x y) ∧ sent.length ≤ 10*k ∧
      repeatIDs (sent.map (Prod.mk y)) ≤ 10*k*(2*H+1) := by
  intro E s alive peers queue sent
  obtain ⟨_,part,hist⟩ := invariant sliced cover base online a.separate a.valid pos budget width n
  have one : queue.length ≤ 1 := part.instructionPeak hist (a.separate n)
    (fun z r ev => (a.valid n z r ev).1) alive k y (w.earlier (by omega) hy)
  have count : sent.length ≤ 10*k := slicedOutgoing peers (s.front y) (s.back y) (H-10*k) k
    queue (List.Pairwise.filter alive (erasedUnique _)) one
  refine ⟨(repeatTraffic sliced a cover base online pos budget width n y hy).1, count, ?_⟩
  apply Nat.le_trans (volume (H := H) _ ?_) (Nat.mul_le_mul_right _ (by simpa using count))
  intro c hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hp
  obtain ⟨⟨q,opt⟩,got,hit⟩ := List.mem_flatMap.mp hv
  cases opt with
  | none => simp at hit
  | some pair =>
    obtain ⟨dir,j⟩ := pair
    simp at hit
    have pq : p = q := hit.2
    subst p
    unfold queue incoming at got
    split at got
    case isFalse => simp at got
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp got)
    obtain ⟨packet,msg,eq⟩ := List.mem_map.mp hu
    have same : packet = q := congrArg Prod.fst eq
    subst packet
    simp only [receipts, List.mem_flatMap, List.mem_append] at msg
    obtain ⟨⟨l,r⟩,_,msg⟩ := msg
    rcases msg with msg | msg <;> unfold tagged at msg <;> split at msg <;> simp at msg
    all_goals subst q; exact ⟨List.length_take_le .., List.length_take_le ..⟩

open Classical in
/-- Before delivery losses, destination filtering deletes attempts from the
whole-neighborhood repeat list on the same channels, preserving multiplicity. -/
theorem sliceIncoming (n : Nat) (y : α) (hy : w.live (5*n+3) y) :
    let E := linksAt sliced w H k (seed links ids) (schedule starts)
    let s := states sliced w H k (seed links ids) (schedule starts) n
    let alive := fun x => decide (w.live (5*n+3) x)
    let peers := (s.front y ++ s.back y).eraseDups.filter alive
    let boxes := receipts w E (5*n) H s.front s.back (schedule starts n)
    let queue := incoming alive s.front s.back (fun x z =>
      (boxes x).map fun p => (p, instruction k (s.front x) (s.back x) z))
    let send := fun z => (queue z).flatMap fun item =>
      match item.2 with
      | none => []
      | some (dir,j) => if y ∈ repeatSlice (H-10*k) k j (if dir then s.front z else s.back z)
          then [item.1] else []
    let full := incoming alive s.front s.back (fun x z =>
      if selected k s.front s.back x z then boxes x else [])
    let copies := attempts peers send
    copies.Sublist (attempts peers full) ∧ copies.length ≤ 2*(4*k+1) ∧
      repeatIDs copies ≤ 2*(4*k+1)*(2*H+1) := by
  intro E s alive peers boxes queue send full copies
  obtain ⟨_,part,hist⟩ := invariant sliced cover base online a.separate a.valid pos budget width n
  have sub : copies.Sublist (attempts peers full) := by
    apply fewerAttempts
    intro z hz
    have live : w.live (5*n+3) z := of_decide_eq_true (List.mem_filter.mp hz).2
    have one : (queue z).length ≤ 1 := part.instructionPeak hist (a.separate n)
      (fun u r ev => (a.valid n u r ev).1) alive k z (w.earlier (by omega) live)
    unfold send
    cases eq : queue z with
    | nil => simp
    | cons item rest =>
      rw [eq] at one
      have empty : rest = [] := by simpa using one
      subst rest
      obtain ⟨p,opt⟩ := item
      cases opt with
      | none => simp
      | some pair =>
        obtain ⟨dir,j⟩ := pair
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        by_cases hit : y ∈ repeatSlice (H-10*k) k j (if dir then s.front z else s.back z)
        case neg => simp [hit]
        simp only [hit, ↓reduceIte]
        apply List.singleton_sublist.mpr
        have got : (p,some (dir,j)) ∈ queue z := by simp [eq]
        unfold queue incoming at got
        unfold full incoming
        split at got
        case isFalse => simp at got
        rename_i aliveZ
        simp only [aliveZ, ↓reduceIte]
        obtain ⟨u,hu,msg⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp got)
        obtain ⟨q,hq,inst⟩ := List.mem_map.mp msg
        have mark : selected k s.front s.back u z := by
          apply Classical.byContradiction
          intro miss
          simp [selected] at miss
          simp [instruction, miss.1, miss.2] at inst
        have same : q = p := congrArg Prod.fst inst
        subst q
        exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨u,hu,by simpa [mark] using hq⟩)
  have cap := (repeatTraffic sliced a cover base online pos budget width n y hy).2
  exact ⟨sub, Nat.le_trans sub.length_le cap.1, Nat.le_trans (smallerTraffic sub) cap.2.1⟩

theorem paths (s : Nat) (x y : α) (hx : w.live s x) (hy : w.live s y)
    (pair : joined (schedule starts) groups (s/5) x y) :
    Mesh.Path (linksAt sliced w H k (seed links ids) (schedule starts) s) x y := by
  obtain ⟨parts,bands,hist⟩ := invariant sliced cover base online a.separate a.valid pos budget width (s/5)
  obtain ⟨d,hd,xd,yd⟩ := (hist x y (w.earlier (by omega) hx) (w.earlier (by omega) hy)).mpr pair
  obtain ⟨i,u,rfl⟩ := List.mem_iff_getElem.mp xd
  obtain ⟨j,v,rfl⟩ := List.mem_iff_getElem.mp yd
  have wide : s%5*k < H-10*k := by
    have := Nat.mul_le_mul_right k (show s%5 ≤ 4 by omega)
    omega
  have span := (bands.installed d hd).1.spanPaths pos budget
    (quietAt sliced w H k (seed links ids) (schedule starts) (s/5)).hold (s%5) (by omega) wide
  rw [show 5*(s/5)+s%5 = s by omega] at span
  by_cases le : i ≤ j
  · exact (span i j u v le hx hy).1
  exact (span j i v u (by omega) hy hx).2

theorem crossing (c : Nat) (z r x y : α) (ev : (z,r) ∈ starts c)
    (left : joined starts groups c x z) (right : joined starts groups c y r)
    (s : Nat) (due : c+9 ≤ s) (hx : w.live s x) (hy : w.live s y) :
    Mesh.Path (linksAt sliced w H k (seed links ids) (schedule starts) s) x y := by
  apply paths sliced a cover base online pos budget width s x y hx hy
  apply persists (a := (c+4)/5+1) (by omega)
  exact Or.inr ⟨(z,r),(scheduled starts).mpr ⟨c,ev,rfl⟩,
    Or.inl (a.side c _ ev z (by simp) x left),Or.inr (a.side c _ ev r (by simp) y right)⟩

end

section
variable {starts : Nat → List (α × α)} {links : α → α → Prop} {ids : α → List α}
    (a : Sequential starts groups w)
    (cover : ∀ x, w.live 0 x → ∃ s, groups s ∧ x ∈ s)
    (base : ∀ s, groups s → s.Nodup ∧ s.length ≤ H+1 ∧
      ∀ x ∈ s, w.live 0 x ∧ ids x = s ∧ ∀ y, links x y ↔ y ∈ s ∧ y ≠ x)
    (online : ∀ x y, links x y → w.live 0 x)
    (pos : 0 < W) (width : 25*k+1 ≤ H)
include a cover base online pos width

/-- A budget on either execution suffices. The two switches read ordinary
links only at refresh and at the decision, both before the next boundary. -/
theorem sameRun (allowed : w.Budget (linksAt sliced w H k (seed links ids) (schedule starts)) W k ∨
    w.Budget (graph w H (events := schedule starts) (seed links ids)) W k) :
    states sliced w H k (seed links ids) (schedule starts) =
      run w H (events := schedule starts) (seed links ids) ∧
    linksAt sliced w H k (seed links ids) (schedule starts) =
      graph w H (events := schedule starts) (seed links ids) := by
  let S := states sliced w H k (seed links ids) (schedule starts)
  let U := run w H (events := schedule starts) (seed links ids)
  let E := linksAt sliced w H k (seed links ids) (schedule starts)
  let F := graph w H (events := schedule starts) (seed links ids)
  have same : S = U := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      have phase (i : Nat) (hi : i < 5) : E (5*n+i) = F (5*n+i) := by
        unfold E F
        rw [atPhase sliced _ _ _ _ _ n i hi, inside _ _ _ _ n i hi]
        exact congrArg (fun s => hold w s (5*n) i) ih
      have first : E (5*n) = F (5*n) := phase 0 (by decide)
      have p : plan w E (5*n) H = plan w F (5*n) H := by
        funext row x
        exact congrArg (fun G => plan w (fun _ => G) (5*n) H row x) first
      have c : cutover w E (5*n) = cutover w F (5*n) :=
        congrArg (fun G => cutover w (fun _ => G) (5*n)) (phase 4 (by decide))
      have mail : receipts w E (5*n) H = receipts w F (5*n) H := by
        funext row rev pairs x
        simp only [receipts, p]
      refine (advance sliced w H k _ _ n).trans (Eq.trans ?_ (transition w H _ _ n).symm)
      change selectiveStep sliced w H k (5*n) E (S n) _ = step w H (5*n) F (U n) _
      rcases allowed with b | b
      · obtain ⟨_,part,hist⟩ := invariant sliced cover base online a.separate a.valid pos b width n
        refine (selectiveStep_eq sliced part hist (a.separate n) (a.valid n) pos b
          (quietAt sliced _ _ _ _ _ n) width).trans ?_
        change step w H (5*n) E (S n) _ = step w H (5*n) F (U n) _
        simp only [step, ih, mail, p, c]
      · obtain ⟨_,part,hist⟩ := reserves cover base online a.separate a.valid pos b width n
        refine Eq.trans ?_ (selectiveStep_eq sliced part hist (a.separate n) (a.valid n) pos b
          (retained _ _ _ _ n) width)
        change selectiveStep sliced w H k (5*n) E (S n) _ = selectiveStep sliced w H k (5*n) F (U n) _
        simp only [selectiveStep, selectiveNotices, slicedNotices, ih, mail, p, c]
  exact ⟨same, congrArg (fun (f : Nat → Boundary α) j => hold w (f (j/5)) (5*(j/5)) (j%5)) same⟩

theorem budget_iff : w.Budget (linksAt sliced w H k (seed links ids) (schedule starts)) W k ↔
    w.Budget (graph w H (events := schedule starts) (seed links ids)) W k := by
  constructor
  · intro b
    rw [← (sameRun sliced a cover base online pos width (.inl b)).2]
    exact b
  · intro b
    rw [(sameRun sliced a cover base online pos width (.inr b)).2]
    exact b

end
end Selective

theorem Sequential.crossing {starts : Nat → List (α × α)} {links : α → α → Prop} {ids : α → List α}
    (a : Sequential starts groups w)
    (cover : ∀ x, w.live 0 x → ∃ s, groups s ∧ x ∈ s)
    (base : ∀ s, groups s → s.Nodup ∧ s.length ≤ H+1 ∧
      ∀ x ∈ s, w.live 0 x ∧ ids x = s ∧ ∀ y, links x y ↔ y ∈ s ∧ y ≠ x)
    (online : ∀ x y, links x y → w.live 0 x)
    (pos : 0 < W) (budget : w.Budget (graph w H (seed links ids) (schedule starts)) W k)
    (width : 25*k+1 ≤ H) (c : Nat) (z r x y : α) (ev : (z,r) ∈ starts c)
    (left : joined starts groups c x z) (right : joined starts groups c y r)
    (s : Nat) (due : c+9 ≤ s) (hx : w.live s x) (hy : w.live s y) :
    Mesh.Path (graph w H (seed links ids) (schedule starts) s) x y := by
  apply continuous cover base online a.separate a.valid pos budget width s x y hx hy
  apply persists (a := (c+4)/5+1) (by omega)
  exact Or.inr ⟨(z,r),(scheduled starts).mpr ⟨c,ev,rfl⟩,
    Or.inl (a.side c _ ev z (by simp) x left),Or.inr (a.side c _ ev r (by simp) y right)⟩

open Classical in
/-- Count both directions together before switch departures, even when
unrelated networks use the same broadcast rounds for their own merges. -/
theorem Sequential.decisionPeak {links : α → α → Prop} {ids : α → List α}
    (a : Sequential starts groups w)
    (cover : ∀ x, w.live 0 x → ∃ s, groups s ∧ x ∈ s)
    (base : ∀ s, groups s → s.Nodup ∧ s.length ≤ H+1 ∧
      ∀ x ∈ s, w.live 0 x ∧ ids x = s ∧ ∀ y, links x y ↔ y ∈ s ∧ y ≠ x)
    (online : ∀ x y, links x y → w.live 0 x)
    (pos : 0 < W) (budget : w.Budget (graph w H (seed links ids) (schedule starts)) W k)
    (width : 25*k+1 ≤ H) (n : Nat) (x : α) (hx : w.live (5*n+4) x)
    (partners : List α) (nd : partners.Nodup) :
    let t := 5*n
    let E := graph w H (seed links ids) (schedule starts)
    let s := run w H (seed links ids) (schedule starts) n
    let alive := fun y => decide (w.live (t+4) y)
    let mail := collect alive s.front s.back
      (collect (fun y => decide (w.live (t+3) y)) s.front s.back
        (receipts w E t H s.front s.back (schedule starts n)))
    let wants := fun u v => v ∈ readMail H false u (plan w E t H s.front u) (mail u) ∨
      v ∈ readMail H true u (plan w E t H s.back u) (mail u)
    (∀ y ∈ partners, wants x y ∨ (w.live (t+4) y ∧ wants y x)) →
      partners.length ≤ 2*H := by
  intro t E s alive mail wants source
  obtain ⟨_,part,hist⟩ := reserves cover base online a.separate a.valid pos budget width n
  have cycles := part.callerPlans hist (a.separate n) (a.valid n) pos budget
    (retained w H (seed links ids) (schedule starts) n) width rfl
  apply partnerPeak (alive := alive) (x := x) _ (decide_eq_true hx) partners nd
    (f := fun u => readMail H false u (plan w E t H s.front u) (mail u))
    (b := fun u => readMail H true u (plan w E t H s.back u) (mail u))
  · intro y hy
    exact (source y hy).imp_right fun h => ⟨decide_eq_true h.1,h.2⟩
  · exact fun y hy => cycles y (of_decide_eq_true hy)

omit [DecidableEq α] in
private theorem payloadBound (peers : List α) (payload : α → List α)
    (small : ∀ y ∈ peers, (payload y).length ≤ 2*H) :
    (peers.flatMap payload).length ≤ peers.length * (2*H) := by
  induction peers with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ (2*H)]
    exact Nat.add_le_add (small y (by simp)) (ih fun z hz => small z (by simp [hz]))

/-- One packet per ordinary neighbor at the start of renewal. Count both
ordered rows in full, even where they overlap, before delivery losses. -/
theorem Sequential.refreshPeak {links : α → α → Prop} {ids : α → List α}
    (a : Sequential starts groups w)
    (cover : ∀ x, w.live 0 x → ∃ s, groups s ∧ x ∈ s)
    (base : ∀ s, groups s → s.Nodup ∧ s.length ≤ H+1 ∧
      ∀ x ∈ s, w.live 0 x ∧ ids x = s ∧ ∀ y, links x y ↔ y ∈ s ∧ y ≠ x)
    (online : ∀ x y, links x y → w.live 0 x)
    (pos : 0 < W) (budget : w.Budget (graph w H (seed links ids) (schedule starts)) W k)
    (width : 25*k+1 ≤ H) (n : Nat) (x : α) (hx : w.live (5*n) x)
    (peers : List α) (nd : peers.Nodup)
    (edge : ∀ y ∈ peers, graph w H (seed links ids) (schedule starts) (5*n) x y) :
    let s := run w H (seed links ids) (schedule starts) n
    let packet := fun u => s.front u ++ s.back u
    peers.length ≤ 2*H ∧ (peers.flatMap packet).length ≤ 2*H * (2*H) ∧
      (peers.flatMap fun _ => packet x).length ≤ 2*H * (2*H) := by
  intro s packet
  obtain ⟨_,part,_⟩ := reserves cover base online a.separate a.valid pos budget width n
  obtain ⟨xs,mem,here⟩ := part.cover x hx
  obtain ⟨f,b,exactLinks⟩ := part.installed xs mem
  have short : ∀ u ∈ xs, (packet u).length ≤ 2*H := by
    intro u hu
    obtain ⟨i,hi,ei⟩ := List.getElem_of_mem hu
    obtain ⟨j,hj,ej⟩ := List.getElem_of_mem (List.mem_reverse.mpr hu)
    obtain ⟨_,_,_,ef⟩ := f.cover i hi
    obtain ⟨_,_,_,eb⟩ := b.cover j hj
    rw [ei] at ef
    rw [ej] at eb
    change (s.front u ++ s.back u).length ≤ _
    rw [List.length_append, ef, eb, List.length_take, List.length_take]
    omega
  have sub : peers ⊆ packet x := fun y hy => List.mem_append.mpr ((exactLinks x here y).mp (edge y hy))
  have cap := Nat.le_trans (nd.length_le_of_subset sub) (short x here)
  have bound := Nat.mul_le_mul_right (2*H) cap
  refine ⟨cap, Nat.le_trans (payloadBound peers packet ?_) bound,
    Nat.le_trans (payloadBound peers (fun _ => packet x) (fun _ _ => short x here)) bound⟩
  intro y hy
  apply short
  rcases List.mem_append.mp (sub hy) with h | h
  · obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem here
    obtain ⟨_,_,_,eq⟩ := f.cover i hi
    rw [eq] at h
    exact (List.mem_append.mp (List.mem_of_mem_take h)).elim List.mem_of_mem_drop List.mem_of_mem_take
  · apply List.mem_reverse.mp
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_reverse.mpr here)
    obtain ⟨_,_,_,eq⟩ := b.cover i hi
    rw [eq] at h
    exact (List.mem_append.mp (List.mem_of_mem_take h)).elim List.mem_of_mem_drop List.mem_of_mem_take

/-- The actual truncated traffic, including attempts on links about to disappear. -/
theorem Sequential.cappedPeak {links : α → α → Prop} {ids : α → List α}
    (a : Sequential starts groups w)
    (cover : ∀ x, w.live 0 x → ∃ s, groups s ∧ x ∈ s)
    (base : ∀ s, groups s → s.Nodup ∧ s.length ≤ H+1 ∧
      ∀ x ∈ s, w.live 0 x ∧ ids x = s ∧ ∀ y, links x y ↔ y ∈ s ∧ y ≠ x)
    (online : ∀ x y, links x y → w.live 0 x)
    (pos : 0 < W) (budget : w.Budget (graph w H (seed links ids) (schedule starts)) W k)
    (width : 25*k+1 ≤ H) (n : Nat) (x : α) (hx : w.live (5*n) x)
    (peers : List α) (nd : peers.Nodup)
    (edge : ∀ y ∈ peers, graph w H (seed links ids) (schedule starts) (5*n) x y) :
    let s := run w H (seed links ids) (schedule starts) n
    let packet := fun u => (s.front u).take (replyWidth H) ++ (s.back u).take (replyWidth H)
    (peers.flatMap packet).length ≤ 2*H * (2*replyWidth H) ∧
      (peers.flatMap fun _ => packet x).length ≤ 2*H * (2*replyWidth H) := by
  intro s packet
  have deg := (a.refreshPeak cover base online pos budget width n x hx peers nd edge).1
  have bound := Nat.mul_le_mul_right (2*replyWidth H) deg
  have short (u : α) : (packet u).length ≤ 2*replyWidth H := by
    simp only [packet, List.length_append, List.length_take]
    omega
  exact ⟨Nat.le_trans (payloadBound peers packet (fun u _ => short u)) bound,
    Nat.le_trans (payloadBound peers (fun _ => packet x) (fun _ _ => short x)) bound⟩

end Batch
end Boundary
end MeshProtocol.Splice.CycleRows
