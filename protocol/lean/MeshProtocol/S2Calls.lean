import MeshProtocol.S2

namespace Mesh.S2.Calls

variable {Id State : Type}

/-- Local state includes the incident graph, clock and fixed choice tape.
`alone` processes a round in which no interaction with another survivor occurs. -/
structure Rule (Id State : Type) where
  dial : State → Id → Prop
  alone : State → State

structure Trace (Id State : Type) where
  view : Nat → Id → State
  edge : Nat → Id → Id → Prop

def touched (p : Rule Id State) (r : Trace Id State) (t : Nat) (u v : Id) :=
  r.edge t u v ∨ p.dial (r.view t u) v ∨ p.dial (r.view t v) u

/-- Necessary transition properties for the run retaining just u and v from d.
Before d other nodes may interact arbitrarily. -/
structure PairRun (p : Rule Id State) (r : Trace Id State) (u v : Id) (d : Nat) : Prop where
  initial : ¬r.edge 0 u v
  necessary : ∀ t, r.edge (t+1) u v → touched p r t u v
  quiet : ∀ t, d ≤ t+1 → ¬touched p r t u v →
    r.view (t+1) u = p.alone (r.view t u) ∧ r.view (t+1) v = p.alone (r.view t v)
  ends : ∀ t, d ≤ t → ∀ z, r.edge t u z → z = v

/-- Each row comes from a different run, retaining only its row owner from d. -/
structure Solo (p : Rule Id State) (r : Trace Id State) (s : Nat → Id → State)
    (u : Id) (d : Nat) : Prop where
  common : ∀ t, t < d → r.view t u = s t u
  step : ∀ t, d ≤ t+1 → s (t+1) u = p.alone (s t u)

variable {p : Rule Id State} {r : Trace Id State} {s : Nat → Id → State}
  {u v : Id} {d R : Nat}

def recorded (p : Rule Id State) (s : Nat → Id → State) (endTick : Nat) (u v : Id) :=
  ∃ t, t < endTick ∧ p.dial (s t u) v

theorem cover (hd : 0 < d) (hne : u ≠ v) (pair : PairRun p r u v d)
    (a : Solo p r s u d) (b : Solo p r s v d)
    (window : ∃ i, d ≤ i ∧ i ≤ d+R ∧ Path (r.edge i) u v) :
    recorded p s (d+R) u v ∨ recorded p s (d+R) v u := by
  apply Classical.byContradiction
  intro miss
  have inv (i : Nat) (hi : i ≤ d+R) : ¬r.edge i u v ∧
      r.view i u = s i u ∧ r.view i v = s i v := by
    induction i with
    | zero => exact ⟨pair.initial, a.common 0 hd, b.common 0 hd⟩
    | succ t ih =>
      obtain ⟨off, hu, hv⟩ := ih (by omega)
      have silent : ¬touched p r t u v := by
        unfold touched
        rw [hu, hv]
        rintro (e | x | y)
        · exact off e
        · exact miss (.inl ⟨t, hi, x⟩)
        · exact miss (.inr ⟨t, hi, y⟩)
      refine ⟨fun e => silent (pair.necessary t e), ?_⟩
      by_cases h : d ≤ t+1
      · obtain ⟨x, y⟩ := pair.quiet t h silent
        rw [x, y, hu, hv, a.step t h, b.step t h]
        exact ⟨rfl, rfl⟩
      · exact ⟨a.common _ (by omega), b.common _ (by omega)⟩
  obtain ⟨i, lo, hi, path⟩ := window
  have stuck (z : Id) (walk : Path (r.edge i) u z) : u = z := by
    induction walk with
    | here => rfl
    | step _ e ih =>
      rw [← ih] at e
      have eq := pair.ends i lo _ e
      rw [eq] at e
      exact False.elim ((inv i hi).1 e)
  exact hne (stuck v path)

/-- Overapproximation for a lower bound. On a surviving contact even the peer's
full old state may be disclosed. The global selector can suppress any eligible
edge; its result is visible only on incident contacts. Tapes are fixed. -/
structure Frame (Id State : Type) where
  localState : Id → State
  link : Id → Id → Prop

structure Machine (Id State : Type) where
  call : State → Id → Prop
  update : State → (Id → State → Prop → Prop) → State
  keep : Frame Id State → (Id → Prop) → Id → Id → Prop

namespace Machine
variable (M : Machine Id State) (init : Frame Id State)

def rule : Rule Id State := ⟨M.call, fun x => M.update x (fun _ _ _ => False)⟩

def contact (f : Frame Id State) (live : Id → Prop) (x y : Id) :=
  live x ∧ live y ∧ x ≠ y ∧
    (f.link x y ∨ M.call (f.localState x) y ∨ M.call (f.localState y) x)

def advance (f : Frame Id State) (live : Id → Prop) : Frame Id State where
  localState x := M.update (f.localState x) fun y z bit =>
    M.contact f live x y ∧ z = f.localState y ∧ bit = M.keep f live x y
  link x y := M.contact f live x y ∧ M.keep f live x y

def run (L : Nat → Id → Prop) : Nat → Frame Id State
  | 0 => init
  | t+1 => M.advance (run L t) (L (t+1))

def trace (L : Nat → Id → Prop) : Trace Id State :=
  ⟨fun t => (M.run init L t).localState, fun t => (M.run init L t).link⟩

theorem isolated (f : Frame Id State) (live : Id → Prop) (x : Id)
    (h : ∀ y, ¬M.contact f live x y) :
    (M.advance f live).localState x = M.rule.alone (f.localState x) := by
  unfold advance rule
  simp [h]

variable (L : Nat → Id → Prop) (A : Id → Nat → Id → Prop)

def rows (A : Id → Nat → Id → Prop) (t : Nat) (x : Id) := (M.trace init (A x)).view t x

theorem soloRun (pre : ∀ t < d, L t = A u t)
    (one : ∀ t ≥ d, ∀ y, A u t y → y = u) :
    Solo M.rule (M.trace init L) (M.rows init A) u d := by
  constructor
  · intro t ht
    have eq : M.run init L t = M.run init (A u) t := by
      induction t with
      | zero => rfl
      | succ i ih => rw [run, run, pre _ ht, ih (by omega)]
    simp [trace, rows, eq]
  · intro t ht
    apply M.isolated
    exact fun y c => c.2.2.1 (one _ ht y c.2.1).symm

theorem pairRun (hd : 0 < d) (off : ¬init.link u v) (sym : ∀ t, (M.trace init L).edge t v u →
    (M.trace init L).edge t u v) (two : ∀ t ≥ d, ∀ y, L t y → y = u ∨ y = v) :
    PairRun M.rule (M.trace init L) u v d := by
  refine ⟨off, fun _ e => e.1.2.2.2, ?_, ?_⟩
  · intro t ht silent
    constructor <;> apply M.isolated <;> intro y c
    · rcases two _ ht y c.2.1 with rfl | rfl
      · exact c.2.2.1 rfl
      · exact silent c.2.2.2
    · rcases two _ ht y c.2.1 with rfl | rfl
      · rcases c.2.2.2 with e | a | b
        · exact silent (.inl (sym t e))
        · exact silent (.inr (.inr a))
        · exact silent (.inr (.inl b))
      · exact c.2.2.1 rfl
  · intro t ht z e
    cases t with
    | zero => omega
    | succ i => exact (two _ ht z e.1.2.1).resolve_left (Ne.symm e.1.2.2.1)

theorem runCover (hd : 0 < d) (hne : u ≠ v) (off : ¬init.link u v)
    (sym : ∀ t, (M.trace init L).edge t v u → (M.trace init L).edge t u v)
    (two : ∀ t ≥ d, ∀ y, L t y → y = u ∨ y = v)
    (pre : ∀ x, x = u ∨ x = v → ∀ t < d, L t = A x t)
    (one : ∀ x, ∀ t ≥ d, ∀ y, A x t y → y = x)
    (window : ∃ i, d ≤ i ∧ i ≤ d+R ∧ Path ((M.trace init L).edge i) u v) :
    recorded M.rule (M.rows init A) (d+R) u v ∨
    recorded M.rule (M.rows init A) (d+R) v u :=
  cover hd hne (M.pairRun init L hd off sym two)
    (M.soloRun init L A (pre u (.inl rfl)) (one u))
    (M.soloRun init L A (pre v (.inr rfl)) (one v)) window

def silentState (a : State) : Nat → State
  | 0 => a
  | t+1 => M.rule.alone (silentState a t)

def exposes (f : Frame Id State) (radius : Nat) (x y : Id) :=
  f.link x y ∨ ∃ t < 1 + radius, M.call (M.silentState (f.localState x) t) y

/-- Read the row at q on the actual run A₀. Only the alternative pair run L
needs a repair window; after q the row uses no further observations. -/
theorem lateCover (A₀ : Nat → Id → Prop) (q : Nat) (ne : u ≠ v)
    (pre : ∀ i ≤ q, L i = A₀ i)
    (sym : ∀ t, (M.trace init L).edge t v u → (M.trace init L).edge t u v)
    (two : ∀ t > q, ∀ y, L t y → y = u ∨ y = v)
    (win : ∃ i, q+1 ≤ i ∧ i ≤ q+1+R ∧ Path ((M.trace init L).edge i) u v) :
    M.exposes (M.run init A₀ q) R u v ∨ M.exposes (M.run init A₀ q) R v u := by
  let f := M.run init A₀ q
  let B := fun i => L (q+i)
  have sameRun (i : Nat) (hi : i ≤ q) : M.run init L i = M.run init A₀ i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [run, run, pre _ hi, ih (by omega)]
  have shift (i : Nat) : M.run f B i = M.run init L (q+i) := by
    induction i with
    | zero => exact (sameRun q (Nat.le_refl q)).symm
    | succ i ih => exact congrArg (fun a => M.advance a (L (q+i+1))) ih
  have edges (i : Nat) : (M.trace f B).edge i = (M.trace init L).edge (q+i) := by
    simp only [trace, shift]
  by_cases e : f.link u v
  · exact .inl (.inl e)
  have pair := M.pairRun f B (d := 1) (by decide) e
    (fun t => by rw [edges]; exact sym _) (fun t ht => two (q+t) (by omega))
  let row := fun t x => M.silentState (f.localState x) t
  have solo (x : Id) : Solo M.rule (M.trace f B) row x 1 := by
    constructor
    · intro t ht
      obtain rfl : t = 0 := by omega
      rfl
    · intros; rfl
  have w : ∃ i, 1 ≤ i ∧ i ≤ 1+R ∧ Path ((M.trace f B).edge i) u v := by
    obtain ⟨i, lo, hi, path⟩ := win
    refine ⟨i-q, by omega, by omega, ?_⟩
    rw [edges, show q+(i-q) = i by omega]
    exact path
  exact (cover (by decide) ne pair (solo u) (solo v) w).imp Or.inr Or.inr

end Machine

namespace Waves

def adj (n i j : Nat) := i ≤ n ∧ j ≤ n ∧ (i+1 = j ∨ j+1 = i)

def line (n : Nat) : Net Nat where
  nodes := List.range (n+1)
  inhabited := by simp
  edge := adj n
  ends := by simp only [adj, List.mem_range]; intros; omega
  flip := by unfold adj; intros; omega
  connected := by
    intro u v hu hv
    simp only [List.mem_range] at hu hv
    induction v with
    | zero =>
      suffices ∀ j ≤ u, Path (adj n) u (u-j) by simpa using this u (by omega)
      intro j hj
      induction j with
      | zero => exact .here
      | succ j ih => exact .step (ih (by omega)) (by unfold adj; omega)
    | succ v ih => exact .step (ih (by omega)) (by unfold adj; omega)

def plan (n W : Nat) (retain : Nat → Prop) : World Nat where
  live t z := z ≤ n ∧ (t = 0 ∨ z % 4 < 2) ∧ (t ≤ W ∨ retain z)
  earlier := by
    intro i j u le h
    exact ⟨h.1, h.2.1.imp_left (by omega), h.2.2.imp_left (by omega)⟩
  channel _ _ _ := False

/-- Even a departed observer loses at most one original neighbour per window. -/
theorem budget (n W k : Nat) (hk : 1 ≤ k) (retain : Nat → Prop) :
    (plan n W retain).ArchivedBudget (line n) W k := by
  intro v _ b
  let loss := fun z => (line n).edge v z ∧ (plan n W retain).live b z ∧
    ¬(plan n W retain).live (b+W) z
  by_cases h : ∃ z, loss z
  · obtain ⟨z, hz⟩ := h
    refine ⟨[z], hk, ?_⟩
    intro y e l g
    have hy : loss y := ⟨e, l, g⟩
    simp only [loss, line, adj, plan] at hz hy
    exact List.mem_singleton.mpr (by omega)
  · exact ⟨[], Nat.zero_le _, fun z e l g => (h ⟨z, e, l, g⟩).elim⟩

def solos (n W x : Nat) := (plan n W (· = x)).live

/-- Only test the protocol on admissible two-wave inputs. -/
structure Repairs (M : Machine Nat State) (init : Frame Nat State) (n W k R : Nat) : Prop where
  initial : init.link = adj n
  symmetric : ∀ keep, (plan n W keep).ArchivedBudget (line n) W k →
    ∀ t x y, (M.trace init (plan n W keep).live).edge t x y →
      (M.trace init (plan n W keep).live).edge t y x
  window : ∀ keep, (plan n W keep).ArchivedBudget (line n) W k → ∀ j x y,
    (plan n W keep).live (j+R) x → (plan n W keep).live (j+R) y →
    ∃ i, j ≤ i ∧ i ≤ j+R ∧ Path ((M.trace init (plan n W keep).live).edge i) x y

/-- One fixed row per candidate, independent of the other endpoint. -/
theorem Repairs.cover {M : Machine Nat State} {init : Frame Nat State} {n W k R x y : Nat}
    (h : Repairs M init n W k R) (hk : 1 ≤ k)
    (hx : x ≤ n) (hy : y ≤ n) (sx : x % 4 < 2) (sy : y % 4 < 2)
    (ne : x ≠ y) (far : ¬adj n x y) :
    recorded M.rule (M.rows init (solos n W)) (W+1+R) x y ∨
    recorded M.rule (M.rows init (solos n W)) (W+1+R) y x := by
  let keep := fun z => z = x ∨ z = y
  have ok := budget n W k hk keep
  refine M.runCover init (plan n W keep).live (solos n W) (Nat.succ_pos W) ne
    (by rw [h.initial]; exact far) (fun t => h.symmetric keep ok t y x) ?_ ?_ ?_
    (h.window keep ok (W+1) x y ⟨hx, .inr sx, .inr (.inl rfl)⟩
      ⟨hy, .inr sy, .inr (.inr rfl)⟩)
  · intro t ht z hz
    exact hz.2.2.resolve_left (by omega)
  · intro z _ t ht
    funext a
    simp [solos, plan, show t ≤ W by omega]
  · intro z t ht a ha
    exact ha.2.2.resolve_left (by omega)

theorem flatBound {α : Type} (l : List Nat) (f : Nat → List α) (b : Nat)
    (h : ∀ i ∈ l, (f i).length ≤ b) : (l.flatMap f).length ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := ih (fun j hj => h j (by simp [hj]))
    have := h i (by simp)
    omega

theorem square (l s : List Nat) (hl : l.Nodup) (hs : s.Nodup) :
    let p := l.flatMap fun x => s.map (Prod.mk x)
    p.Nodup ∧ p.length = l.length * s.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hl
    obtain ⟨nd, len⟩ := ih hd
    simp only [List.flatMap_cons, List.nodup_append, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul, len]
    refine ⟨⟨List.Pairwise.map _ (fun a b ne eq => ne (congrArg Prod.snd eq)) hs, nd, ?_⟩,
      Nat.add_comm ..⟩
    intro a ha b hb eq
    subst b
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨z, hz, he⟩ := List.mem_flatMap.mp hb
    obtain ⟨w, _, e⟩ := List.mem_map.mp he
    cases e
    exact hx hz

/-- Even bounding only solo attempts through the first post-wave window forces
linear peak cost. Count both orientations; each row gets two free diagonal/block slots. -/
theorem Repairs.lowerBound {M : Machine Nat State} {init : Frame Nat State} {m W k R B : Nat}
    (h : Repairs M init (4*m-1) W k R) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (out : Nat → Nat → List Nat)
    (cap : ∀ x ≤ 4*m-1, x % 4 < 2 → ∀ t < W+1+R, (out x t).length ≤ B)
    (calls : ∀ x ≤ 4*m-1, x % 4 < 2 → ∀ t < W+1+R, ∀ y,
      M.call ((M.trace init (solos (4*m-1) W x)).view t x) y → y ∈ out x t) :
    m-1 ≤ (W+1+R)*B := by
  let s := (List.range (2*m)).map fun i => i + 2*(i/2)
  have size : s.length = 2*m := by simp [s]
  have nd : s.Nodup := List.Pairwise.map _ (by intro a b ne eq; omega)
    List.nodup_range
  have valid : ∀ x ∈ s, x ≤ 4*m-1 ∧ x % 4 < 2 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    omega
  let row := fun x => (List.range (W+1+R)).flatMap (out x)
  have hit : ∀ x ∈ s, ∀ y, recorded M.rule (M.rows init (solos (4*m-1) W)) (W+1+R) x y →
      y ∈ row x := by
    rintro x hx y ⟨t, ht, a⟩
    exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
      calls x (valid x hx).1 (valid x hx).2 t ht y a⟩
  let entries := fun x => (x,4*(x/4)) :: (x,4*(x/4)+1) ::
    ((row x).map (Prod.mk x) ++ (row x).map fun y => (y,x))
  have bound := flatBound s entries (2*((W+1+R)*B)+2) (by
    intro x hx
    have r := flatBound (List.range (W+1+R)) (out x) B (fun t ht =>
      cap x (valid x hx).1 (valid x hx).2 t (List.mem_range.mp ht))
    rw [List.length_range] at r
    simp only [entries, row, List.length_cons, List.length_append, List.length_map]
    omega)
  obtain ⟨unique, len⟩ := square s s nd nd
  have count := unique.length_le_of_subset (l₂ := s.flatMap entries) (by
    intro p hp
    obtain ⟨x, hx, e⟩ := List.mem_flatMap.mp hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp e
    obtain ⟨ax, bx⟩ := valid x hx
    obtain ⟨ay, by'⟩ := valid y hy
    apply List.mem_flatMap.mpr
    by_cases same : y = 4*(x/4) ∨ y = 4*(x/4)+1
    · exact ⟨x, hx, by simp [entries]; exact same.imp_right Or.inl⟩
    rcases h.cover hk ax ay bx by' (by omega) (by unfold adj; omega) with a | a
    · exact ⟨x, hx, by simp [entries, hit x hx y a]⟩
    · exact ⟨y, hy, by simp [entries, hit y hy x a]⟩)
  rw [len] at count
  have := Nat.le_of_mul_le_mul_left (Nat.le_trans count bound) (by omega)
  omega

/-- The second wave can be delayed arbitrarily without changing the budget W. -/
theorem latePairs {M : Machine Nat State} {init : Frame Nat State} {n W k R q x y : Nat}
    (hk : 1 ≤ k) (hq : W ≤ q)
    (hx : x ≤ n) (hy : y ≤ n) (sx : x % 4 < 2) (sy : y % 4 < 2) (ne : x ≠ y)
    (repair : ∀ keep, (plan n q keep).ArchivedBudget (line n) W k →
      (∀ t, (M.trace init (plan n q keep).live).edge t y x →
        (M.trace init (plan n q keep).live).edge t x y) ∧
      ((plan n q keep).live (q+1+R) x → (plan n q keep).live (q+1+R) y →
        ∃ i, q+1 ≤ i ∧ i ≤ q+1+R ∧ Path ((M.trace init (plan n q keep).live).edge i) x y)) :
    let f := M.run init (plan n W (fun _ => True)).live q
    M.exposes f R x y ∨ M.exposes f R y x := by
  let keep := fun z => z = x ∨ z = y
  have ok : (plan n q keep).ArchivedBudget (line n) W k := by
    intro v hv b
    obtain ⟨l, cap, mem⟩ := budget n q k hk keep v hv b
    exact ⟨l, cap, fun z e a gone => mem z e a fun alive =>
      gone ((plan n q keep).earlier (Nat.add_le_add_left hq b) alive)⟩
  obtain ⟨sym, win⟩ := repair keep ok
  refine M.lateCover init (plan n q keep).live (plan n W (fun _ => True)).live q ne
    ?_ sym ?_ (win ⟨hx, .inr sx, .inr (.inl rfl)⟩ ⟨hy, .inr sy, .inr (.inr rfl)⟩)
  · intro i hi
    funext z
    simp [plan, hi]
  · intro t ht z hz
    exact hz.2.2.resolve_left (by omega)

end Waves

namespace Machine
variable {M : Machine Id State} {input : Id → Prop}

/-- Ghost invariant, not an input directory. `safe` can depend on the input;
only the machine (including its calls on failed attempts) is uniform. -/
structure Discipline (M : Machine Id State) (input : Id → Prop) where
  safe : State → Prop
  dial : ∀ a, safe a → ∀ y, M.call a y → input y
  step : ∀ a, safe a → ∀ inbox : Id → State → Prop → Prop,
    (∀ y b bit, inbox y b bit → input y ∧ safe b) → safe (M.update a inbox)

/-- Includes any preparation prefix; no constraint on dormant states. -/
theorem safeRun (D : Discipline M input) (init : Frame Id State)
    (start : ∀ x, input x → D.safe (init.localState x))
    (L : Nat → Id → Prop) (inside : ∀ i x, L i x → input x)
    (q : Nat) (x : Id) (hx : input x) : D.safe ((M.run init L q).localState x) := by
  induction q generalizing x with
  | zero => exact start x hx
  | succ t ih =>
    rw [run]
    apply D.step _ (ih x hx)
    rintro y b bit ⟨c, rfl, _⟩
    have hy := inside _ y c.2.1
    exact ⟨hy, ih y hy⟩

theorem exposedInput (D : Discipline M input) (init : Frame Id State)
    (start : ∀ x, input x → D.safe (init.localState x))
    (links : ∀ x y, init.link x y → input y)
    (L : Nat → Id → Prop) (inside : ∀ i x, L i x → input x)
    (q R : Nat) (x y : Id) (hx : input x)
    (hit : M.exposes (M.run init L q) R x y) : input y := by
  rcases hit with e | ⟨t, ht, call⟩
  · cases q with
    | zero => exact links x y e
    | succ i => exact inside (i+1) y e.1.2.1
  · apply D.dial _ _ y call
    clear ht call
    induction t with
    | zero => exact safeRun D init start L inside q x hx
    | succ i ih => exact D.step _ ih (fun _ _ _ => False) (fun _ _ _ h => False.elim h)

end Machine
end Mesh.S2.Calls
