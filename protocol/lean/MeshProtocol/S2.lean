import Std

namespace Mesh.S2

variable {Id : Type}

/-- Reachability in one fixed ordinary graph. -/
inductive Path (E : Id → Id → Prop) (u : Id) : Id → Prop where
  | here : Path E u u
  | step {v w} : Path E u v → E v w → Path E u w

/-- The finite carrier describes the input, not a local directory. -/
structure Net (Id : Type) where
  nodes : List Id
  inhabited : nodes ≠ []
  edge : Id → Id → Prop
  ends : ∀ {u v}, edge u v → u ∈ nodes ∧ v ∈ nodes ∧ u ≠ v
  flip : ∀ {u v}, edge u v → edge v u
  connected : ∀ {u v}, u ∈ nodes → v ∈ nodes → Path edge u v

namespace Net
variable (G : Net Id)

/-- Membership in the local list at u. No calls or closures in preparation. -/
def prep (G : Net Id) : Nat → Id → Id → Prop
  | 0, u, z => z = u ∨ G.edge u z
  | t+1, u, z => G.prep t u z ∨ ∃ v, G.edge v u ∧ G.prep t v z

def Ready (t : Nat) := ∀ u ∈ G.nodes, ∀ z, G.prep t u z ↔ z ∈ G.nodes

theorem sound {u z : Id} {t : Nat} (hu : u ∈ G.nodes) (h : G.prep t u z) :
    z ∈ G.nodes := by
  induction t generalizing u with
  | zero =>
    rw [prep] at h
    rcases h with rfl | e
    · exact hu
    · exact (G.ends e).2.1
  | succ t ih =>
    rw [prep] at h
    rcases h with old | ⟨v, e, msg⟩
    · exact ih hu old
    · exact ih (G.ends e).1 msg

theorem spread {z u : Id} (p : Path G.edge z u) :
    ∃ b, ∀ t ≥ b, G.prep t u z := by
  induction p with
  | here =>
    refine ⟨0, fun t _ => ?_⟩
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih => exact Or.inl (ih (Nat.zero_le _))
  | step p e ih =>
    obtain ⟨b, h⟩ := ih
    refine ⟨b+1, fun t ht => ?_⟩
    cases t with
    | zero => omega
    | succ t => exact Or.inr ⟨_, e, h t (by omega)⟩

private theorem uniform (xs : List Id) (P : Id → Nat → Prop)
    (h : ∀ x ∈ xs, ∃ b, ∀ t ≥ b, P x t) :
    ∃ b, ∀ t ≥ b, ∀ x ∈ xs, P x t := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := h x (by simp)
    obtain ⟨b, hb⟩ := ih fun y hy => h y (by simp [hy])
    refine ⟨max a b, fun t ht y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | mem
    · exact ha t (by omega)
    · exact hb t (by omega) y mem

/-- One finite bound for all receivers and origins, even with arbitrary extra waiting. -/
theorem prepared : ∃ b, ∀ t ≥ b, G.Ready t := by
  apply uniform G.nodes (fun u t => ∀ z, G.prep t u z ↔ z ∈ G.nodes)
  intro u hu
  obtain ⟨b, hb⟩ := uniform G.nodes (fun z t => G.prep t u z)
    (fun _ hz => G.spread (G.connected hz hu))
  exact ⟨b, fun t ht z => ⟨G.sound hu, hb t ht z⟩⟩

end Net

structure State (Id : Type) where
  knows : Id → Id → Prop
  edge : Id → Id → Prop

def Net.start (G : Net Id) (t : Nat) : State Id :=
  ⟨fun u z => u ∈ G.nodes ∧ G.prep t u z, G.edge⟩

def State.union (a b : State Id) : State Id :=
  ⟨fun u z => a.knows u z ∨ b.knows u z, fun u v => a.edge u v ∨ b.edge u v⟩

structure World (Id : Type) where
  live : Nat → Id → Prop
  earlier : ∀ {i j u}, i ≤ j → live j u → live i u
  channel : Nat → Id → Id → Prop

def State.call (s : State Id) (u v : Id) := u ≠ v ∧ s.knows u v

namespace World
variable (w : World Id) (s : State Id)

/-- Only delivery and installation test survival. The caller uses the old snapshot. -/
def next (i : Nat) (a : State Id) : State Id where
  knows u z := w.live (i+1) u ∧ (a.knows u z ∨ ∃ v, w.live (i+1) v ∧
    (((a.edge v u ∨ w.channel i v u) ∧ a.knows v z) ∨ (a.call v u ∧ z = v)))
  edge u v := w.live (i+1) u ∧ w.live (i+1) v ∧
    (a.edge u v ∨ a.call u v ∨ a.call v u)

def run : Nat → State Id
  | 0 => s
  | i+1 => w.next i (run i)

variable {w s} {i j : Nat} {u v z : Id}

theorem keep (ij : i ≤ j) (hu : w.live j u) (h : (w.run s i).knows u z) :
    (w.run s j).knows u z := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h
  | succ j ih =>
    by_cases e : i = j+1
    · subst i; exact h
    · exact ⟨hu, Or.inl (ih (by omega) (w.earlier (by omega) hu))⟩

theorem deliver (hu : w.live (i+1) u) (hv : w.live (i+1) v)
    (e : (w.run s i).edge u v ∨ w.channel i u v) (h : (w.run s i).knows u z) :
    (w.run s (i+1)).knows v z :=
  ⟨hv, Or.inr ⟨u, hu, Or.inl ⟨e, h⟩⟩⟩

theorem install (hu : w.live (i+1) u) (hv : w.live (i+1) v) (ne : u ≠ v)
    (h : (w.run s i).knows u v) : (w.run s (i+1)).edge u v :=
  ⟨hu, hv, Or.inr (Or.inl ⟨ne, h⟩)⟩

/-- Inclusion, not equality: the same lemma works during a merger. -/
structure Side (s : State Id) (G : Net Id) : Prop where
  lists : ∀ {u v}, u ∈ G.nodes → v ∈ G.nodes → s.knows u v
  edges : ∀ {u v}, G.edge u v → s.edge u v

variable {G : Net Id}

theorem sideStart {t : Nat} (h : G.Ready t) : Side (G.start t) G :=
  ⟨fun {_ _} hu hv => ⟨hu, (h _ hu _).mpr hv⟩, fun e => e⟩

theorem Side.direct (a : Side s G) (mu : u ∈ G.nodes) (mv : v ∈ G.nodes)
    (hu : w.live (i+1) u) (hv : w.live (i+1) v) (ne : u ≠ v) :
    (w.run s (i+1)).edge u v :=
  install hu hv ne (keep (Nat.zero_le i) (w.earlier (Nat.le_succ i) hu) (a.lists mu mv))

theorem Side.internal (a : Side s G) (mu : u ∈ G.nodes) (mv : v ∈ G.nodes)
    (hu : w.live i u) (hv : w.live i v) : Path (w.run s i).edge u v := by
  cases i with
  | zero =>
    have lift {x y} (p : Path G.edge x y) : Path s.edge x y := by
      induction p with
      | here => exact .here
      | step _ e ih => exact .step ih (a.edges e)
    exact lift (G.connected mu mv)
  | succ i =>
    by_cases ne : u = v
    · subst v; exact .here
    · exact .step .here (a.direct mu mv hu hv ne)

variable {A B : Net Id} {x y : Id} {c : Nat}

/-- One direction of the exchange. No ordinary link is inferred from the channel. -/
structure Contact (w : World Id) (A B : Net Id) (x y : Id) (c : Nat) : Prop where
  left : x ∈ A.nodes
  right : y ∈ B.nodes
  hx : w.live (c+2) x
  hy : w.live (c+2) y
  incoming : w.channel c y x

namespace Contact
variable (h : Contact w A B x y c) (a : Side s A) (b : Side s B)
include h b in
theorem first (mv : v ∈ B.nodes) : (w.run s (c+1)).knows x v :=
  deliver (w.earlier (Nat.le_succ _) h.hy) (w.earlier (Nat.le_succ _) h.hx)
    (Or.inr h.incoming) (keep (Nat.zero_le c) (w.earlier (by omega) h.hy) (b.lists h.right mv))

include h a b in
theorem second (mu : u ∈ A.nodes) (mv : v ∈ B.nodes) (hu : w.live (c+2) u) :
    (w.run s (c+2)).knows u v := by
  by_cases e : x = u
  · subst u; exact keep (Nat.le_succ _) hu (h.first b mv)
  · exact deliver h.hx hu (Or.inl (a.direct h.left mu (w.earlier (Nat.le_succ _) h.hx)
      (w.earlier (Nat.le_succ _) hu) e)) (h.first b mv)

-- Neither channel participant needs to survive the transition out of the deadline.
include h a b in
theorem afterDeadline (t : c+2 ≤ i) (mu : u ∈ A.nodes) (mv : v ∈ B.nodes)
    (hu : w.live (i+1) u) (hv : w.live (i+1) v) (ne : u ≠ v) :
    (w.run s (i+1)).edge u v :=
  install hu hv ne (keep t (w.earlier (Nat.le_succ _) hu)
    (h.second a b mu mv (w.earlier (by omega) hu)))

-- At the deadline the call from x to v has already completed.
include h a b in
theorem cross (t : c+2 ≤ i) (mu : u ∈ A.nodes) (mv : v ∈ B.nodes)
    (hu : w.live i u) (hv : w.live i v) : Path (w.run s i).edge u v := by
  by_cases e : i = c+2
  · subst i
    have p := a.internal mu h.left hu h.hx
    by_cases eq : x = v
    · subst v; exact p
    · exact .step p (install h.hx hv eq (h.first b mv))
  · cases i with
    | zero => omega
    | succ i =>
      by_cases eq : u = v
      · subst v; exact .here
      · exact .step .here (h.afterDeadline a b (by omega) mu mv hu hv eq)
end Contact

/-- The window tests survival at its right endpoint (no returns). -/
def Windows (w : World Id) (s : State Id) (u v : Id) (a R : Nat) :=
  Path (w.run s a).edge u v ∧ ∀ j ≥ a, w.live (j+R) u → w.live (j+R) v →
    ∃ t, j ≤ t ∧ t ≤ j+R ∧ Path (w.run s t).edge u v

private theorem continuous {a R : Nat} (hu : w.live a u) (hv : w.live a v)
    (p : ∀ t ≥ a, w.live t u → w.live t v → Path (w.run s t).edge u v) :
    Windows w s u v a R :=
  ⟨p a (Nat.le_refl _) hu hv, fun j hj lu lv =>
    ⟨j, Nat.le_refl _, Nat.le_add_right _ _, p j hj
      (w.earlier (Nat.le_add_right _ _) lu) (w.earlier (Nat.le_add_right _ _) lv)⟩⟩

def Inside (w : World Id) (s : State Id) (G : Net Id) (R : Nat) :=
  ∀ u ∈ G.nodes, ∀ v ∈ G.nodes, Windows w s u v 0 R

theorem Side.windows (h : Side s G) (start : ∀ z ∈ G.nodes, w.live 0 z) (R : Nat) :
    Inside w s G R := fun u mu v mv =>
  continuous (start u mu) (start v mv) fun _ _ => h.internal mu mv

theorem single {t : Nat} (ready : G.Ready t) (start : ∀ z ∈ G.nodes, w.live 0 z) :
    Inside w (G.start t) G 0 := (sideStart ready).windows start 0

def Across (w : World Id) (s : State Id) (A B : Net Id) (c R : Nat) :=
  ∀ u ∈ A.nodes, ∀ v ∈ B.nodes, w.live (c+2) u → w.live (c+2) v →
    ∃ a, c ≤ a ∧ a ≤ c+2 ∧ Windows w s u v a R

theorem Contact.windows (h : Contact w A B x y c) (a : Side s A) (b : Side s B)
    (R : Nat) : Across w s A B c R := fun _ mu _ mv hu hv =>
  ⟨c+2, by omega, Nat.le_refl _, continuous hu hv fun _ ht => h.cross a b ht mu mv⟩

/-- Exactly two rounds on one bidirectional external channel. -/
def join (w : World Id) (x y : Id) (c : Nat) : World Id :=
  { w with channel := fun i u v => c ≤ i ∧ i < c+2 ∧
      ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) }

/-- Independent preparation times; all four obligations concern the same run.
    Even the budget and disjointness are unnecessary for this implication. -/
theorem merge {p q : Nat} (ra : A.Ready p) (rb : B.Ready q)
    (sa : ∀ z ∈ A.nodes, w.live 0 z) (sb : ∀ z ∈ B.nodes, w.live 0 z)
    (mx : x ∈ A.nodes) (my : y ∈ B.nodes) (lx : w.live (c+2) x) (ly : w.live (c+2) y) :
    let r := w.join x y c
    let init := (A.start p).union (B.start q)
    Inside r init A 0 ∧ Inside r init B 0 ∧ Across r init A B c 0 ∧ Across r init B A c 0 := by
  let r := w.join x y c
  let init := (A.start p).union (B.start q)
  have a : Side init A := ⟨fun mu mv => Or.inl ((sideStart ra).lists mu mv), Or.inl⟩
  have b : Side init B := ⟨fun mu mv => Or.inr ((sideStart rb).lists mu mv), Or.inr⟩
  have ab : Contact r A B x y c := ⟨mx, my, lx, ly, Nat.le_refl c, by omega, Or.inr ⟨rfl, rfl⟩⟩
  have ba : Contact r B A y x c := ⟨my, mx, ly, lx, Nat.le_refl c, by omega, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨a.windows (w := r) sa 0, b.windows (w := r) sb 0,
    ab.windows a b 0, ba.windows b a 0⟩
/-- A cover of length ≤ k counts distinct lost original neighbours, even
    if the input enumeration repeats an ID. No liveness test on the observer. -/
def Budget (w : World Id) (G : Net Id) (W k : Nat) :=
  ∀ v ∈ G.nodes, ∀ b : Nat, ∃ lost : List Id, lost.length ≤ k ∧
    ∀ z, G.edge v z → w.live b z → ¬ w.live (b+W) z → z ∈ lost

def stable (nodes : List Id) : World Id where
  live _ u := u ∈ nodes
  earlier _ h := h
  channel _ _ _ := False

theorem stableBudget (nodes : List Id) (G : Net Id) (W k : Nat) :
    (stable nodes).Budget G W k := fun _ _ _ =>
  ⟨[], Nat.zero_le _, fun _ _ h n => False.elim (n h)⟩

/-- The two mediators disappear together at D+1; everyone else stays. -/
def exit (A B : Net Id) (x y : Id) (c : Nat) : World Id :=
  join {
    live := fun i u => (u ∈ A.nodes ∨ u ∈ B.nodes) ∧ (i ≤ c+2 ∨ (u ≠ x ∧ u ≠ y))
    earlier := by
      intro i j u ij h
      exact ⟨h.1, h.2.imp_left (fun le => Nat.le_trans ij le)⟩
    channel := fun _ _ _ => False } x y c

theorem exitBudget (sep : ∀ z ∈ A.nodes, z ∉ B.nodes) (mx : x ∈ A.nodes)
    (my : y ∈ B.nodes) (c W k : Nat) (hk : 1 ≤ k) :
    (exit A B x y c).Budget A W k ∧ (exit A B x y c).Budget B W k := by
  constructor
  · intro v _ b
    refine ⟨[x], hk, ?_⟩
    intro z e _ gone
    have m := (A.ends e).2.1
    by_cases h : z = x
    · simp [h]
    · exact False.elim (gone ⟨Or.inl m, Or.inr ⟨h, fun eq => sep z m (eq.symm ▸ my)⟩⟩)
  · intro v _ b
    refine ⟨[y], hk, ?_⟩
    intro z e _ gone
    have m := (B.ends e).2.1
    by_cases h : z = y
    · simp [h]
    · exact False.elim (gone ⟨Or.inr m, Or.inr ⟨fun eq => sep z (eq.symm ▸ mx) m, h⟩⟩)

/-- The survivor edge and both absences hold on the very schedule whose budgets we check. -/
theorem exitWitness (sep : ∀ z ∈ A.nodes, z ∉ B.nodes) (mx : x ∈ A.nodes)
    (my : y ∈ B.nodes) (mu : u ∈ A.nodes) (mv : v ∈ B.nodes) (ux : u ≠ x) (vy : v ≠ y)
    (c W k : Nat) (hk : 1 ≤ k) :
    ∃ p q, A.Ready p ∧ B.Ready q ∧
      let r := exit A B x y c
      let init := (A.start p).union (B.start q)
      r.Budget A W k ∧ r.Budget B W k ∧ r.live (c+2) x ∧ r.live (c+2) y ∧
      ¬ r.live (c+3) x ∧ ¬ r.live (c+3) y ∧ (r.run init (c+3)).edge u v := by
  obtain ⟨p, hp⟩ := A.prepared
  obtain ⟨q, hq⟩ := B.prepared
  have ra := hp p (Nat.le_refl _)
  have rb := hq q (Nat.le_refl _)
  let r := exit A B x y c
  let init := (A.start p).union (B.start q)
  have a : Side init A := ⟨fun ma mb => Or.inl ((sideStart ra).lists ma mb), Or.inl⟩
  have b : Side init B := ⟨fun ma mb => Or.inr ((sideStart rb).lists ma mb), Or.inr⟩
  have h : Contact r A B x y c :=
    ⟨mx, my, ⟨Or.inl mx, Or.inl (Nat.le_refl _)⟩, ⟨Or.inr my, Or.inl (Nat.le_refl _)⟩,
      (Nat.le_refl _), by omega, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨ba, bb⟩ := exitBudget sep mx my c W k hk
  refine ⟨p, q, ra, rb, ba, bb, h.hx, h.hy, ?_, ?_, h.afterDeadline a b (Nat.le_refl _) mu mv ?_ ?_ ?_⟩
  · exact fun l => l.2.elim (by omega) (fun n => n.1 rfl)
  · exact fun l => l.2.elim (by omega) (fun n => n.2 rfl)
  · exact ⟨Or.inl mu, Or.inr ⟨ux, fun e => sep u mu (e.symm ▸ my)⟩⟩
  · exact ⟨Or.inr mv, Or.inr ⟨fun e => sep v (e.symm ▸ mx) mv, vy⟩⟩
  · exact fun e => sep u mu (e.symm ▸ mv)
end World

/-- Finite support for memory, calls (a subset of memory), and ordinary edges.
    The cover is used only in the proof, never by the local transition. -/
def Supported (C : List Id) (s : State Id) :=
  ∀ ⦃u v⦄, s.knows u v ∨ s.edge u v → u ∈ C ∧ v ∈ C

theorem Net.support (G : Net Id) (t : Nat) : Supported G.nodes (G.start t) := by
  intro u v h
  rcases h with m | e
  · exact ⟨m.1, G.sound m.1 m.2⟩
  · exact ⟨(G.ends e).1, (G.ends e).2.1⟩

theorem World.support {C : List Id} {w : World Id} {s : State Id}
    (init : Supported C s) (port : ∀ i u v, w.channel i u v → v ∈ C) (t : Nat) :
    Supported C (w.run s t) := by
  induction t with
  | zero => exact init
  | succ i ih =>
    intro u z h
    rw [run] at h
    rcases h with ⟨_, old | ⟨v, _, msg | call⟩⟩ | ⟨_, _, edge | fwd | rev⟩
    · exact ih (.inl old)
    · refine ⟨?_, (ih (.inl msg.2)).2⟩
      exact msg.1.elim (fun e => (ih (.inr e)).2) (port i v u)
    · obtain ⟨dial, rfl⟩ := call
      exact (ih (.inl dial.2)).symm
    · exact ih (.inr edge)
    · exact ih (.inl fwd.2)
    · exact (ih (.inl rev.2)).symm

theorem World.singleSupport (G : Net Id) (w : World Id)
    (off : ∀ i u v, ¬w.channel i u v) (p t : Nat) :
    Supported G.nodes (w.run (G.start p) t) :=
  support (G.support p) (fun i u v h => (off i u v h).elim) t

theorem World.mergeSupport (A B : Net Id) (w : World Id) {x y : Id}
    (mx : x ∈ A.nodes) (my : y ∈ B.nodes) (p q c t : Nat) :
    Supported (A.nodes ++ B.nodes)
      ((w.join x y c).run ((A.start p).union (B.start q)) t) := by
  apply support
  · intro u v h
    simp only [List.mem_append]
    rcases h with (a | b) | (a | b)
    · exact (A.support p (.inl a)).imp Or.inl Or.inl
    · exact (B.support q (.inl b)).imp Or.inr Or.inr
    · exact (A.support p (.inr a)).imp Or.inl Or.inl
    · exact (B.support q (.inr b)).imp Or.inr Or.inr
  · intro i u v h
    rcases h.2.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact List.mem_append.mpr (.inr my)
    · exact List.mem_append.mpr (.inl mx)

/-- Through the opening tick even the caller's disclosure stays on its own side.
    Ordinary edges keep this property for one more transition. -/
theorem World.isolation {A B : Net Id} (sep : ∀ z ∈ A.nodes, z ∉ B.nodes)
    (w : World Id) (x y : Id) (p q c : Nat) :
    let r := (w.join x y c).run ((A.start p).union (B.start q))
    ∀ i ≤ c, ∀ ⦃u z⦄, (r i).knows u z ∨ (r i).edge u z ∨ (r (i+1)).edge u z →
      (u ∈ A.nodes ↔ z ∈ A.nodes) := by
  intro r i
  induction i with
  | zero =>
    intro _ u z h
    have base : ∀ ⦃a b⦄, (r 0).knows a b ∨ (r 0).edge a b →
        (a ∈ A.nodes ↔ b ∈ A.nodes) := by
      intro a b hab
      have left : a ∈ A.nodes ∧ b ∈ A.nodes ∨ a ∈ B.nodes ∧ b ∈ B.nodes := by
        rcases hab with (m | m) | (e | e)
        · exact .inl (A.support p (.inl m))
        · exact .inr (B.support q (.inl m))
        · exact .inl (A.support p (.inr e))
        · exact .inr (B.support q (.inr e))
      rcases left with l | l
      · exact ⟨fun _ => l.2, fun _ => l.1⟩
      · exact ⟨fun ma => (sep a ma l.1).elim, fun mb => (sep b mb l.2).elim⟩
    rcases h with m | e | ⟨_, _, old | fwd | rev⟩
    · exact base (.inl m)
    · exact base (.inr e)
    · exact base (.inr old)
    · exact base (.inl fwd.2)
    · exact (base (.inl rev.2)).symm
  | succ i ih =>
    intro t u z h
    specialize ih (by omega)
    have mem : ∀ ⦃a b⦄, (r (i+1)).knows a b → (a ∈ A.nodes ↔ b ∈ A.nodes) := by
      intro a b m
      rcases m with ⟨_, old | ⟨v, _, msg | call⟩⟩
      · exact ih (.inl old)
      · rcases msg.1 with edge | port
        · exact (ih (.inr (.inl edge))).symm.trans (ih (.inl msg.2))
        · exact (Nat.not_le_of_lt t port.1).elim
      · obtain ⟨dial, rfl⟩ := call
        exact (ih (.inl dial.2)).symm
    rcases h with m | e | ⟨_, _, old | fwd | rev⟩
    · exact mem m
    · exact ih (.inr (.inr e))
    · exact ih (.inr (.inr old))
    · exact mem fwd.2
    · exact (mem rev.2).symm

end Mesh.S2
