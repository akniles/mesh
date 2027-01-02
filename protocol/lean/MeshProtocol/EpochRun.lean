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

end Boundary
end MeshProtocol.Splice.CycleRows
