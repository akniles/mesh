import MeshProtocol.Packets
import MeshProtocol.Admission

namespace Mesh.Band.Roster

/-- Filter the observed open links by old internal contacts and our own
repair attempts. Incoming calls need not carry a network identifier. -/
def classify (links old calls : List Nat) :=
  links.filter fun y => old.contains y || calls.contains y

variable {w : World Nat} {side : Nat → Prop} {t r : Nat}
  {e : Nat → Nat → Nat → Prop} {ns : Nat → Nat → List Nat}
  {s : Roster w side t}

theorem reciprocal {x y : Nat} (hy : w.live (t+1) y)
    (h : request w ns t r x y) : request w ns t r y x := by
  obtain ⟨ne, _, v, hv, a, b⟩ := h
  exact ⟨Ne.symm ne, hy, v, hv, b, a⟩

/-- Other networks may send their own packets, but each sender lists
only its own side. Only the internal packet layer generates repair calls.
The link report includes bridges and already reflects both closure vetoes. -/
theorem classifyNext (cur : Accurate s.next e ns)
    (same : ∀ v y, w.live t v → y ∈ ns t v → (side v ↔ side y))
    (links calls : Nat → List Nat)
    (observe : ∀ x, side x → w.live (t+2) x →
      (links x).Nodup ∧ ∀ y, y ∈ links x ↔
        x ≠ y ∧ w.live (t+2) y ∧ e (t+2) x y ∧ e (t+2) y x)
    (dial : ∀ x y, side x → w.live (t+2) x →
      (y ∈ calls x ↔ request w ns t r x y))
    (record : ∀ x, side x → w.live (t+2) x →
      ns (t+2) x = classify (links x) (ns (t+1) x) (calls x))
    (simple : ∀ x, ¬ e (t+2) x x)
    (run : ∀ x y, side x → side y → w.live (t+2) x → w.live (t+2) y → x ≠ y →
      (e (t+2) x y ↔ update w e ns t r x y)) :
    Accurate s.next.next e ns := by
  intro i hi
  let x := s.next.next.name i
  obtain ⟨sx, lx⟩ := (s.next.next.members x).mp ⟨i, hi, rfl⟩
  obtain ⟨nd, seen⟩ := observe x sx lx
  have prev : w.live (t+1) x := w.earlier (by omega) lx
  obtain ⟨a, ha, ax⟩ := (s.next.members x).mpr ⟨sx, prev⟩
  have hist := (cur a ha).2
  rw [ax] at hist
  rw [record x sx lx]
  refine ⟨nd.filter _, ?_⟩
  intro y
  simp only [classify, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem,
    seen, dial x y sx lx, hist y]
  constructor
  · rintro ⟨⟨_, ly, edges⟩, reason⟩
    have sy : side y := by
      rcases reason with ⟨j, hj, eq, _⟩ | ⟨_, _, v, hv, p, q⟩
      · exact ((s.next.members y).mp ⟨j, hj, eq⟩).1
      · have lv : w.live t v := w.earlier (by omega) hv
        exact (same v y lv (List.mem_filter.mp q).1).mp
          ((same v x lv (List.mem_filter.mp p).1).mpr sx)
    obtain ⟨j, hj, rfl⟩ := (s.next.next.members y).mpr ⟨sy, ly⟩
    exact ⟨j, hj, rfl, edges⟩
  · rintro ⟨j, hj, rfl, edges⟩
    let b := s.next.next.name j
    obtain ⟨sb, lb⟩ := (s.next.next.members b).mp ⟨j, hj, rfl⟩
    have distinct : x ≠ b := by
      intro eq
      have h : e (t+2) x b := edges.1
      rw [eq] at h
      exact simple b h
    refine ⟨⟨distinct, lb, edges⟩, ?_⟩
    have earlier : w.live (t+1) b := w.earlier (by omega) lb
    have f := ((run x b sx sb lx lb distinct).mp edges.1).2.2
    have g := ((run b x sb sx lb lx (Ne.symm distinct)).mp edges.2).2.2
    rcases f with old | h | h
    · rcases g with rev | h | h
      · obtain ⟨d, hd, db⟩ := (s.next.members b).mpr ⟨sb, earlier⟩
        left
        refine ⟨d, hd, db, ?_⟩
        simp only [graph, ax, db]
        exact ⟨old, rev⟩
      · exact Or.inr (reciprocal prev h)
      · exact Or.inr h
    · exact Or.inr h
    · exact Or.inr (reciprocal prev h)

/-- An initial one-way call need not appear in the receiver's call log.
Intersecting the link report with the prepared archive works even if the
archive still contains departed members. -/
theorem archiveStart (links archive : Nat → List Nat)
    (observe : ∀ x, side x → w.live t x → (links x).Nodup ∧ ∀ y,
      y ∈ links x ↔ w.live t y ∧ e t x y ∧ e t y x)
    (known : ∀ x y, side x → w.live t x → w.live t y → (y ∈ archive x ↔ side y))
    (record : ∀ x, side x → w.live t x →
      ns t x = (links x).filter (archive x).contains) : Accurate s e ns := by
  intro i hi
  let x := s.name i
  obtain ⟨sx, lx⟩ := (s.members x).mp ⟨i, hi, rfl⟩
  obtain ⟨nd, seen⟩ := observe x sx lx
  rw [record x sx lx]
  refine ⟨nd.filter _, ?_⟩
  intro y
  simp only [List.mem_filter, List.contains_iff_mem, seen]
  constructor
  · rintro ⟨⟨ly, edges⟩, mem⟩
    obtain ⟨j, hj, rfl⟩ := (s.members y).mpr ⟨(known x y sx lx ly).mp mem, ly⟩
    exact ⟨j, hj, rfl, edges⟩
  · rintro ⟨j, hj, rfl, edges⟩
    obtain ⟨sy, ly⟩ := (s.members _).mp ⟨j, hj, rfl⟩
    exact ⟨⟨ly, edges⟩, (known x _ sx lx ly).mpr sy⟩

private theorem internal (acc : Accurate s e ns) {v y : Nat}
    (sv : side v) (lv : w.live t v) (mem : y ∈ ns t v) : side y := by
  obtain ⟨i, hi, rfl⟩ := (s.members v).mpr ⟨sv, lv⟩
  obtain ⟨j, hj, eq, _⟩ := ((acc i hi).2 y).mp mem
  exact ((s.members y).mp ⟨j, hj, eq⟩).1

/-- The transport enumerates successful senders, not distinct payloads.
Only ordinary links at send time carry repair packets. -/
def Received (w : World Nat) (e : Nat → Nat → Nat → Prop)
    (ns : Nat → Nat → List Nat) (t r x : Nat) (src : List Nat) :=
  src.Nodup ∧ ∀ v, v ∈ src ↔ w.live (t+1) v ∧ e t v x ∧ e t x v ∧
    x ∈ packet r v (ns t v)

def repairCalls (ns : Nat → Nat → List Nat) (t r x : Nat) (src : List Nat) :=
  targets x (src.map fun v => packet r v (ns t v))

theorem fromTransport (group : Nat → Bool)
    (all : ∀ b : Bool, ∃ a : Roster w (fun x => group x = b) t, Accurate a e ns)
    {x : Nat} (live : w.live (t+1) x) {src : List Nat}
    (received : Received w e ns t r x src) :
    (repairCalls ns t r x src).Nodup ∧ ∀ y,
      y ∈ repairCalls ns t r x src ↔ request w ns t r x y := by
  apply targetsSpec live
  intro p
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨lv, _, _, hx⟩ := (received.2 v).mp hv
    exact ⟨v, lv, hx, rfl⟩
  · rintro ⟨v, lv, hx, rfl⟩
    obtain ⟨a, acc⟩ := all (group v)
    obtain ⟨i, hi, eq⟩ := (a.members v).mpr ⟨rfl, w.earlier (by omega) lv⟩
    have mem := (acc i hi).2 x
    rw [eq] at mem
    obtain ⟨j, _, name, edge⟩ := mem.mp (List.mem_filter.mp hx).1
    simp only [graph, eq, name] at edge
    exact ⟨v, (received.2 v).mpr ⟨lv, edge.1, edge.2, hx⟩, rfl⟩

/-- Both endpoints accept repair calls and may close old internal links
outside their local selection unless they themselves call the peer. -/
def repairStep (e : Nat → Nat → Nat → Prop) (ns calls : Nat → Nat → List Nat)
    (u r x y : Nat) :=
  let keep := fun a b => ¬ e u a b ∨ b ∈ packet r a (ns u a) ∨ b ∈ calls u a
  keep x y ∧ keep y x ∧ (e u x y ∨ y ∈ calls u x ∨ x ∈ calls u y)

/-- Reuse the prepared directory to reject misrouted bridge proposals before
calling. This variant still pays linear storage. The bridge policy chooses
which external links to retain; it cannot veto an internal repair. -/
def combinedStep (e : Nat → Nat → Nat → Prop) (ns calls : Nat → Nat → List Nat)
    (archive : Nat → List Nat) (propose retain : Nat → Nat → List Nat) (u r x y : Nat) :=
  let keep := fun a b => ¬ e u a b ∨
    if b ∈ ns u a then b ∈ packet r a (ns u a) ∨ b ∈ calls u a else b ∈ retain u a
  let dial := fun a b => b ∈ calls u a ∨ b ∈ propose u a ∧ b ∉ archive a
  keep x y ∧ keep y x ∧ (e u x y ∨ dial x y ∨ dial y x)

/-- Skip bridge calls to current peers. A closure veto cannot be undone by
redialing, and otherwise the old edge already suffices. Internal repair
intents remain unchanged because they also govern retention. -/
theorem skipLinked {x y u : Nat} (calls propose retain : Nat → Nat → List Nat)
    (archive : Nat → List Nat) (linked : Nat → Nat → List Nat)
    (left : y ∈ linked u x ↔ e u x y) (right : x ∈ linked u y ↔ e u x y) :
    combinedStep e ns calls archive
      (fun v a => (propose v a).filter fun b => b ∉ linked v a) retain u r x y ↔
    combinedStep e ns calls archive propose retain u r x y := by
  by_cases old : e u x y <;> simp [combinedStep, left, right, old]

/-- Old internal contacts are already classified, even if the device skips
the corresponding calls. This preserves the entire ordered output list. -/
theorem classifyMissing (links old calls : List Nat) :
    classify links old (calls.filter fun b => b ∉ old) = classify links old calls := by
  apply List.filter_congr
  intro b _
  apply Bool.eq_iff_iff.mpr
  by_cases h : b ∈ old <;> simp [h]

/-- Retention must use the original repair intentions. Only remove existing
internal neighbors at transmission time, after both closure decisions. -/
theorem dialMissing {x y u : Nat} (calls propose retain : Nat → Nat → List Nat)
    (archive : Nat → List Nat) (left : y ∈ ns u x → e u x y)
    (right : x ∈ ns u y → e u x y) :
    (let keep := fun a b => ¬ e u a b ∨
       if b ∈ ns u a then b ∈ packet r a (ns u a) ∨ b ∈ calls u a else b ∈ retain u a
     let dial := fun a b => b ∈ (calls u a).filter (fun v => v ∉ ns u a) ∨
       b ∈ propose u a ∧ b ∉ archive a
     keep x y ∧ keep y x ∧ (e u x y ∨ dial x y ∨ dial y x)) ↔
    combinedStep e ns calls archive propose retain u r x y := by
  by_cases old : e u x y
  · simp [combinedStep, old]
  · simp [combinedStep, old, mt left old, mt right old]

/-- A repair target is on the caller's side even if it has since left.
Both IDs came from one sender's internal list at the same snapshot. -/
theorem localTarget (group : Nat → Bool)
    (all : ∀ b : Bool, ∃ a : Roster w (fun x => group x = b) t, Accurate a e ns)
    {x y : Nat} (h : request w ns t r x y) : group x = group y := by
  obtain ⟨_, _, v, hv, p, q⟩ := h
  obtain ⟨a, acc⟩ := all (group v)
  have lv : w.live t v := w.earlier (by omega) hv
  have hx : group x = group v := internal acc rfl lv (List.mem_filter.mp p).1
  have hy : group y = group v := internal acc rfl lv (List.mem_filter.mp q).1
  exact hx.trans hy.symm

/-- On a crossing pair, only the bridge policy controls the next link.
An old bridge still needs both retention votes, even if called again.
The two accurate snapshots are supplied by internal maintenance. -/
theorem bridgeStep (group : Nat → Bool)
    (all : ∀ b : Bool, ∃ a : Roster w (fun x => group x = b) t,
      Accurate a e ns ∧ Accurate a.next e ns)
    (calls propose retain : Nat → Nat → List Nat) (archive : Nat → List Nat)
    (foreign : ∀ a b, w.live (t+1) a → w.live (t+1) b → group a ≠ group b → b ∉ archive a)
    (transport : ∀ a, w.live (t+1) a → ∃ src,
      Received w e ns t r a src ∧ calls (t+1) a = repairCalls ns t r a src)
    {x y : Nat} (lx : w.live (t+2) x) (ly : w.live (t+2) y) (cross : group x ≠ group y)
    (run : e (t+2) x y ↔ combinedStep e ns calls archive propose retain (t+1) r x y) :
    e (t+2) x y ↔ (¬ e (t+1) x y ∨ y ∈ retain (t+1) x) ∧
      (¬ e (t+1) y x ∨ x ∈ retain (t+1) y) ∧
      (e (t+1) x y ∨ y ∈ propose (t+1) x ∨ x ∈ propose (t+1) y) := by
  have old : ∀ b : Bool, ∃ a : Roster w (fun x => group x = b) t, Accurate a e ns := by
    intro b
    obtain ⟨a, acc, _⟩ := all b
    exact ⟨a, acc⟩
  have separate : ∀ a b, w.live (t+2) a → w.live (t+2) b → group a ≠ group b →
      b ∉ ns (t+1) a ∧ b ∉ calls (t+1) a ∧ b ∉ archive a := by
    intro a b la lb diff
    have prev : w.live (t+1) a := w.earlier (by omega) la
    obtain ⟨_, _, cur⟩ := all (group a)
    obtain ⟨src, received, eq⟩ := transport a prev
    rw [eq, (fromTransport group old prev received).2 b]
    exact ⟨fun h => diff (Eq.symm (internal cur rfl prev h)),
      fun h => diff (localTarget group old h), foreign a b prev (w.earlier (by omega) lb) diff⟩
  obtain ⟨nx, cx, ax⟩ := separate x y lx ly cross
  obtain ⟨ny, cy, ay⟩ := separate y x ly lx (Ne.symm cross)
  simp [run, combinedStep, nx, cx, ax, ny, cy, ay]

private theorem projectKeep (cur : Accurate s e ns) {x y : Nat}
    (sx : side x) (sy : side y) (lx : w.live t x) (ly : w.live t y)
    (sym : e t x y → e t y x) (p q : Prop) :
    (¬ e t x y ∨ if y ∈ ns t x then p else q) ↔ (¬ e t x y ∨ p) := by
  by_cases edge : e t x y
  · obtain ⟨i, hi, rfl⟩ := (s.members x).mpr ⟨sx, lx⟩
    obtain ⟨j, hj, rfl⟩ := (s.members y).mpr ⟨sy, ly⟩
    have mem := ((cur i hi).2 _).mpr ⟨j, hj, rfl, edge, sym edge⟩
    simp [mem]
  · simp [edge]

/-- A proposal at u+2 comes from a temporary introduction or an open
link absent from the sender's internal list at u. The receiver forwards
to itself or an internal neighbor one round later. This checks provenance,
not whether the policy actually proposes enough replacements. -/
def Routed (w : World Nat) (e introLink : Nat → Nat → Nat → Prop)
    (group : Nat → Bool)
    (ns propose : Nat → Nat → List Nat) (t : Nat) :=
  ∀ v > t, ∀ x y, w.live v x → y ∈ propose v x →
    (v = t+1 ∧ ∃ b, w.live v b ∧ group y ≠ group b ∧ (x = b ∨ x ∈ ns t b)) ∨
    ∃ u a b, t ≤ u ∧ v = u+2 ∧ w.live (u+1) a ∧ w.live (u+2) b ∧
      (introLink u a b ∨ (e u a b ∧ e u b a ∧ b ∉ ns u a)) ∧
      (y = a ∨ y ∈ ns u a) ∧ (x = b ∨ x ∈ ns (u+1) b)

/-- The first inbox receives offers across a bridge. The second receives
forwarded targets, including a local copy. Both are replaced, not appended.
At the first accurate snapshot a temporary offer may already have arrived;
its sender can use the prepared address book before labels are available. -/
structure BridgeMail (w : World Nat) (e introLink : Nat → Nat → Nat → Prop)
    (ns propose : Nat → Nat → List Nat) (group : Nat → Bool) (t : Nat) where
  relay : Nat → Nat → List Nat
  ready : Nat → Nat → List Nat
  offer : Nat → Nat → Nat → Nat → Prop
  share : Nat → Nat → Nat → Nat → Prop
  early : ∀ b y, w.live t b → y ∈ relay t b →
    ∃ a, introLink (t-1) a b ∧ 0 < t ∧ group y = group a
  receive : ∀ u ≥ t, ∀ b y, w.live (u+1) b → (y ∈ relay (u+1) b ↔
    ∃ a, w.live (u+1) a ∧
      (introLink u a b ∨ (e u a b ∧ e u b a ∧ b ∉ ns u a)) ∧
      (y = a ∨ y ∈ ns u a) ∧ offer u a b y)
  forward : ∀ u ≥ t, ∀ x y, w.live (u+1) x → (y ∈ ready (u+1) x ↔
    ∃ b, w.live (u+1) b ∧ y ∈ relay u b ∧
      (x = b ∨ (x ∈ ns u b ∧ e u b x ∧ e u x b)) ∧ share u b x y)
  select : ∀ v > t, ∀ x y, w.live v x → y ∈ propose v x → y ∈ ready v x

/-- A fresh offer reaches an installed bridge three rounds later. The
sender need only survive delivery, and the relay need only survive forwarding.
To cover a changing frontier one must still show that its surviving pairs
are offered, forwarded and selected by the local filters. -/
theorem BridgeMail.install {group : Nat → Bool}
    {introLink : Nat → Nat → Nat → Prop} {propose : Nat → Nat → List Nat}
    (mail : BridgeMail w e introLink ns propose group t)
    {u a b x y : Nat} (start : t ≤ u)
    (la : w.live (u+1) a) (lb : w.live (u+2) b)
    (lx : w.live (u+3) x) (ly : w.live (u+3) y) (cross : group x ≠ group y)
    (hop : introLink u a b ∨ (e u a b ∧ e u b a ∧ b ∉ ns u a))
    (target : y = a ∨ y ∈ ns u a) (sent : mail.offer u a b y)
    (dest : x = b ∨ (x ∈ ns (u+1) b ∧ e (u+1) b x ∧ e (u+1) x b))
    (shared : mail.share (u+1) b x y)
    (select : y ∈ mail.ready (u+2) x → y ∈ propose (u+2) x)
    (all : ∀ c : Bool, ∃ s : Roster w (fun z => group z = c) (u+1),
      Accurate s e ns ∧ Accurate s.next e ns)
    (calls retain : Nat → Nat → List Nat)
    (transport : ∀ z, w.live (u+2) z → ∃ src,
      Received w e ns (u+1) r z src ∧ calls (u+2) z = repairCalls ns (u+1) r z src)
    (keep : e (u+2) x y → y ∈ retain (u+2) x)
    (back : e (u+2) y x → x ∈ retain (u+2) y)
    (run : e (u+3) x y ↔ combinedStep e ns calls (fun _ => []) propose retain (u+2) r x y) :
    e (u+3) x y := by
  have inbox := (mail.receive u start b y (w.earlier (by omega) lb)).mpr
    ⟨a,la,hop,target,sent⟩
  have dial := select ((mail.forward (u+1) (by omega) x y (w.earlier (by omega) lx)).mpr
    ⟨b,lb,inbox,dest,shared⟩)
  apply (bridgeStep group all calls propose retain (fun _ => []) (by simp)
    transport lx ly cross run).mpr
  exact ⟨(Classical.em _).symm.imp_right keep, (Classical.em _).symm.imp_right back,
    Or.inr (Or.inl dial)⟩

/-- Send the local frontier, forward the received offer only to the
relay's local frontier at its own anchor, and dial every forwarded ID. The
future roster is used only to describe which links result. Repetition
still needs a surviving route and a bounded retention policy. -/
theorem BridgeMail.refresh {group : Nat → Bool} {W k u i cut fresh z b x y : Nat}
    {introLink : Nat → Nat → Nat → Prop} {propose : Nat → Nat → List Nat}
    (mail : BridgeMail w e introLink ns propose group t) (start : t ≤ u)
    (pos : 0 < W) (budget : w.Budget e W k) (positive : 0 < k)
    {s : Roster w side u} {q : Roster w side (u+3)}
    (ord : Sorted s) (acc : Accurate s e ns)
    (first : covers (s.graph e) s.n r) (second : covers (s.next.graph e) s.next.n r)
    (third : covers (s.next.next.graph e) s.next.next.n r)
    (bound : cut ≤ s.n) (before : ∀ j, j < s.n → (s.name j ≤ z ↔ j < cut))
    (hi : i < s.n) (front : AtFront cut (5*k+1) i)
    (width : 2*(5*k+1) ≤ r+1) (simple : ¬ e u (s.name i) (s.name i))
    (now : Sorted q) (c : fresh ≤ q.n)
    (afterID : ∀ j, j < q.n → (q.name j ≤ z ↔ j < fresh))
    (lower : Bool) (target : y ∈ (q.half fresh lower).take (2*k+1))
    (la : w.live (u+1) (s.name i)) (lb : w.live (u+2) b)
    (lx : w.live (u+3) x) (ly : w.live (u+3) y) (cross : group x ≠ group y)
    (hop : introLink u (s.name i) b ∨
      (e u (s.name i) b ∧ e u b (s.name i) ∧ b ∉ ns u (s.name i)))
    (send : ∀ v ∈ Mesh.Band.Roster.offer z (5*k+1) (s.name i :: packet r (s.name i) (ns u (s.name i))),
      mail.offer u (s.name i) b v)
    {anchor : Nat}
    (dest : x ∈ Mesh.Band.Roster.offer anchor (5*k+1) (b :: packet r b (ns (u+1) b)))
    (share : ∀ d ∈ Mesh.Band.Roster.offer anchor (5*k+1) (b :: packet r b (ns (u+1) b)),
      ∀ v, mail.share (u+1) b d v)
    (dial : mail.ready (u+2) x ⊆ propose (u+2) x)
    (all : ∀ h : Bool, ∃ a : Roster w (fun v => group v = h) (u+1),
      Accurate a e ns ∧ Accurate a.next e ns)
    (calls retain : Nat → Nat → List Nat)
    (transport : ∀ v, w.live (u+2) v → ∃ src,
      Received w e ns (u+1) r v src ∧ calls (u+2) v = repairCalls ns (u+1) r v src)
    (keep : e (u+2) x y → y ∈ retain (u+2) x)
    (back : e (u+2) y x → x ∈ retain (u+2) y)
    (run : e (u+3) x y ↔ combinedStep e ns calls (fun _ => []) propose retain (u+2) r x y) :
    e (u+3) x y := by
  have mem := refreshedOffer pos budget positive ord acc first second third bound before
    hi front width simple now c afterID lower target
  refine mail.install start la lb lx ly cross hop ?_ (send y mem) ?_ (share x dest y)
    (fun h => dial h) all calls retain transport keep back run
  · exact (List.mem_cons.mp (List.mem_filter.mp mem).1).imp_right
      (fun h => (List.mem_filter.mp h).1)
  rcases List.mem_cons.mp (List.mem_filter.mp dest).1 with eq | h
  · exact .inl eq
  have inside := (List.mem_filter.mp h).1
  obtain ⟨a,accurate,_⟩ := all (group b)
  obtain ⟨j,hj,bj⟩ := (a.members b).mpr ⟨rfl,w.earlier (by omega) lb⟩
  refine .inr ⟨inside,?_⟩
  rw [← bj] at inside ⊢
  obtain ⟨d,_,rfl,edge⟩ := ((accurate j hj).2 x).mp inside
  exact edge

/-- One renewal cycle, for any choice of half on each side. The old
rectangle supplies the route; neither its sender nor its relay has to
last until installation. Iteration still needs a seed and link lifetimes. -/
theorem BridgeMail.renew {group : Nat → Bool} {W k u z h : Nat}
    {introLink : Nat → Nat → Nat → Prop} {propose : Nat → Nat → List Nat}
    (mail : BridgeMail w e introLink ns propose group t) (start : t ≤ u)
    (pos : 0 < W) (budget : w.Budget e W k) (positive : 0 < k)
    {s : Roster w (fun v => group v = false) u}
    {p : Roster w (fun v => group v = true) u}
    {q : Roster w (fun v => group v = false) (u+3)}
    {d : Roster w (fun v => group v = true) (u+3)}
    (os : Sorted s) (op : Sorted p) (oq : Sorted q) (od : Sorted d)
    (acc : Accurate s e ns) (later : Accurate p.next e ns)
    (simple : ∀ v, ¬ e u v v) (nextSimple : ∀ v, ¬ e (u+1) v v)
    (width : 2*(5*k+1) ≤ r+1)
    (s0 : covers (s.graph e) s.n r) (s1 : covers (s.next.graph e) s.next.n r)
    (s2 : covers (s.next.next.graph e) s.next.next.n r)
    (p0 : covers (p.graph e) p.n r) (p1 : covers (p.next.graph e) p.next.n r)
    (p2 : covers (p.next.next.graph e) p.next.next.n r)
    {i j m n : Nat} (ci : i ≤ s.n) (cj : j ≤ p.n) (cm : m ≤ q.n) (cn : n ≤ d.n)
    (si : ∀ l, l < s.n → (s.name l ≤ z ↔ l < i))
    (pj : ∀ l, l < p.n → (p.name l ≤ h ↔ l < j))
    (qm : ∀ l, l < q.n → (q.name l ≤ z ↔ l < m))
    (dn : ∀ l, l < d.n → (d.name l ≤ h ↔ l < n)) (f g : Bool)
    (old : ∀ a ∈ (s.half i f).take (2*k+1), ∀ b ∈ (p.half j g).take (2*k+1),
      e u a b ∧ e u b a)
    (hold : ∀ a ∈ (s.half i f).take (2*k+1), ∀ b ∈ (p.half j g).take (2*k+1),
      w.live (u+1) a → w.live (u+1) b → e u a b → e (u+1) a b)
    (send : ∀ a b, group a = false → e u a b → b ∉ ns u a →
      ∀ v ∈ Mesh.Band.Roster.offer z (5*k+1) (a :: packet r a (ns u a)), mail.offer u a b v)
    (share : ∀ b, group b = true →
      ∀ v ∈ Mesh.Band.Roster.offer h (5*k+1) (b :: packet r b (ns (u+1) b)),
      ∀ y, mail.share (u+1) b v y)
    (dial : ∀ x, mail.ready (u+2) x ⊆ propose (u+2) x)
    (all : ∀ c : Bool, ∃ a : Roster w (fun v => group v = c) (u+1),
      Accurate a e ns ∧ Accurate a.next e ns)
    (calls retain : Nat → Nat → List Nat)
    (transport : ∀ v, w.live (u+2) v → ∃ src,
      Received w e ns (u+1) r v src ∧ calls (u+2) v = repairCalls ns (u+1) r v src)
    {x y : Nat} (tx : x ∈ (d.half n g).take (2*k+1)) (ty : y ∈ (q.half m f).take (2*k+1))
    (keep : e (u+2) x y → y ∈ retain (u+2) x)
    (back : e (u+2) y x → x ∈ retain (u+2) y)
    (run : e (u+3) x y ↔ combinedStep e ns calls (fun _ => []) propose retain (u+2) r x y) :
    e (u+3) x y := by
  obtain ⟨sx,lx⟩ := ((halfMem cn dn g x).mp (List.mem_of_mem_take tx)).1
  obtain ⟨sy,ly⟩ := (halfMem cm qm f y).mp (List.mem_of_mem_take ty)
  have my := (halfMem ci si f y).mpr ⟨⟨sy.1,w.earlier (by omega) sy.2⟩,ly⟩
  have nd : (s.half i f).Nodup := (halfOrder os ci f).imp (by
    intro a b lt; cases f <;> simp at lt <;> omega)

  obtain ⟨a,ma,b,mb,la,lb,ab,ba,dest⟩ := relayPacket pos budget positive op later nextSimple
    p0 p1 p2 cj pj width od cn dn g tx nd my sy.2
    (fun v hv => ((halfMem ci si f v).mp hv).1.2) old hold
  have ga := ((halfMem ci si f a).mp (List.mem_of_mem_take ma)).1.1
  have gb := ((halfMem cj pj g b).mp (List.mem_of_mem_take mb)).1.1
  have foreign : b ∉ ns u a := fun mem => by
    have bad : group b = false := internal acc ga (w.earlier (by omega) la) mem
    simp [gb] at bad
  obtain ⟨l,hl,front,rfl⟩ := halfRank ci ma
  exact mail.refresh start pos budget positive os acc s0 s1 s2 ci si hl
    (by unfold AtFront at front ⊢; omega) width (simple _) oq cm qm f ty la lb lx sy.2
    (by simp [sx,sy.1]) (.inr ⟨ab,ba,foreign⟩) (send _ _ ga ab foreign) dest (share b gb)
    (dial x) all calls retain transport keep back run

theorem BridgeMail.routed {group : Nat → Bool}
    {introLink : Nat → Nat → Nat → Prop} {propose : Nat → Nat → List Nat}
    (mail : BridgeMail w e introLink ns propose group t)
    (external : ∀ u a b, introLink u a b → group a ≠ group b) :
    Routed w e introLink group ns propose t := by
  intro v later x y lx mem
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le later
  rw [show t+1+j = t+j+1 by omega] at *
  obtain ⟨b,lb,inbox,dest,_⟩ := (mail.forward (t+j) (by omega) x y lx).mp
    (mail.select _ later x y lx mem)
  have dst := dest.imp_right And.left
  cases j with
  | zero =>
    obtain ⟨a,h,_,eq⟩ := mail.early b y (w.earlier (by omega) lb) inbox
    exact Or.inl ⟨rfl,b,lb,eq ▸ external _ _ _ h,dst⟩
  | succ j =>
    obtain ⟨a,la,hop,target,_⟩ := (mail.receive (t+j) (by omega) b y
      (w.earlier (by omega) lb)).mp inbox
    exact Or.inr ⟨t+j,a,b,by omega,rfl,la,lb,hop,target,dst⟩

private theorem routedForeign (group : Nat → Bool)
    {introLink : Nat → Nat → Nat → Prop} {propose : Nat → Nat → List Nat}
    (external : ∀ u a b, introLink u a b → group a ≠ group b)
    (route : Routed w e introLink group ns propose t) {v x y : Nat} (later : t < v)
    (past : ∀ u, t ≤ u → u < v → ∀ c : Bool,
      ∃ a : Roster w (fun z => group z = c) u, Accurate a e ns)
    (lx : w.live v x) (mem : y ∈ propose v x) : group x ≠ group y := by
  rcases route v later x y lx mem with ⟨rfl,b,lb,ne,dst⟩ | ⟨u,a,b,ge,rfl,la,lb,hop,target,dest⟩
  · obtain ⟨z,cur⟩ := past t (by omega) (by omega) (group b)
    have eq : group x = group b := dst.elim (congrArg group)
      (internal cur rfl (w.earlier (by omega) lb))
    exact fun h => ne (h.symm.trans eq)
  obtain ⟨s,acc⟩ := past u ge (by omega) (group a)
  have alive : w.live u a := w.earlier (by omega) la
  have diff : group a ≠ group b := by
    rcases hop with h | ⟨ab,ba,missing⟩
    · exact external _ _ _ h
    intro eq
    obtain ⟨i,hi,ai⟩ := (s.members a).mpr ⟨rfl,alive⟩
    obtain ⟨j,hj,bj⟩ := (s.members b).mpr ⟨eq.symm,w.earlier (by omega) lb⟩
    apply missing
    rw [← ai, (acc i hi).2 b]
    exact ⟨j,hj,bj,by simp only [graph, ai, bj]; exact ⟨ab,ba⟩⟩
  obtain ⟨z,cur⟩ := past (u+1) (by omega) (by omega) (group b)
  have gx : group x = group b := dest.elim (congrArg group)
    (internal cur rfl (w.earlier (by omega) lb))
  have gy : group y = group a := target.elim (congrArg group) (internal acc rfl alive)
  rw [gx,gy]
  exact Ne.symm diff

/-- Track both sides together. With routed proposals, the archive filter
can be empty after seeding. Accuracy is proved at both packet send times. -/
theorem maintain {W k : Nat} (pos : 0 < W) (budget : w.Budget e W k)
    (wide : 3*k+1 ≤ r) (group : Nat → Bool)
    (seed : ∀ b : Bool, ∃ a : Roster w (fun x => group x = b) t,
      Sorted a ∧ Accurate a e ns ∧ Accurate a.next e ns ∧
      covers (a.graph e) a.n r ∧ covers (a.next.graph e) a.next.n r)
    (links calls : Nat → Nat → List Nat)
    (observe : ∀ u ≥ t, ∀ x, w.live (u+2) x → (links (u+2) x).Nodup ∧ ∀ y,
      y ∈ links (u+2) x ↔ x ≠ y ∧ w.live (u+2) y ∧ e (u+2) x y ∧ e (u+2) y x)
    (transport : ∀ u ≥ t, ∀ x, w.live (u+1) x → ∃ src,
      Received w e ns u r x src ∧ calls (u+1) x = repairCalls ns u r x src)
    (record : ∀ u ≥ t, ∀ x, w.live (u+2) x →
      ns (u+2) x = classify (links (u+2) x) (ns (u+1) x) (calls (u+1) x))
    (simple : ∀ u ≥ t, ∀ x, ¬ e (u+2) x x)
    (archive : Nat → List Nat) (propose retain : Nat → Nat → List Nat)
    (introLink : Nat → Nat → Nat → Prop)
    (external : ∀ u a b, introLink u a b → group a ≠ group b)
    (mail : BridgeMail w e introLink ns propose group t)
    (sym : ∀ u ≥ t, ∀ x y, e (u+1) x y → e (u+1) y x)
    (run : ∀ u ≥ t, ∀ x y, w.live (u+2) x → w.live (u+2) y →
      x ≠ y → (e (u+2) x y ↔ combinedStep e ns calls archive propose retain (u+1) r x y)) :
    ∀ d, ∀ b : Bool, ∃ a : Roster w (fun x => group x = b) (t+d),
      Sorted a ∧ Accurate a e ns ∧ Accurate a.next e ns ∧
      covers (a.graph e) a.n r ∧ covers (a.next.graph e) a.next.n r := by
  have route := mail.routed external
  intro d
  induction d using Nat.strongRecOn with
  | ind d prior =>
    cases d with
    | zero => exact seed
    | succ d =>
    have ih := prior d (by omega)
    have past : ∀ u, t ≤ u → u < t+d+1 → ∀ c : Bool,
        ∃ a : Roster w (fun z => group z = c) u, Accurate a e ns := by
      intro u ge lt c
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
      obtain ⟨a,_,acc,_⟩ := prior j (by omega) c
      exact ⟨a,acc⟩
    intro b
    obtain ⟨a, ord, acc, cur, old, now⟩ := ih b
    have ge : t ≤ t+d := by omega
    have same : ∀ v y, w.live (t+d) v → y ∈ ns (t+d) v → (group v = b ↔ group y = b) := by
      intro v y lv mem
      obtain ⟨_, _, exactList, _⟩ := ih (group v)
      have eq : group y = group v := internal exactList rfl lv mem
      rw [eq]
    have dial : ∀ x y, w.live (t+d+2) x →
        (y ∈ calls (t+d+1) x ↔ request w ns (t+d) r x y) := by
      intro x y lx
      have prev : w.live (t+d+1) x := w.earlier (by omega) lx
      obtain ⟨src, received, eq⟩ := transport _ ge x prev
      rw [eq]
      exact (fromTransport group (fun c => by
        obtain ⟨z, _, h, _⟩ := ih c
        exact ⟨z, h⟩) prev received).2 y
    have step : ∀ x y, group x = b → group y = b → w.live (t+d+2) x →
        w.live (t+d+2) y → x ≠ y → (e (t+d+2) x y ↔ update w e ns (t+d) r x y) := by
      intro x y hx hy lx ly ne
      have xy : y ∉ propose (t+d+1) x := fun h =>
        routedForeign group external route (by omega) past (w.earlier (by omega) lx) h (hx.trans hy.symm)
      have yx : x ∉ propose (t+d+1) y := fun h =>
        routedForeign group external route (by omega) past (w.earlier (by omega) ly) h (hy.trans hx.symm)
      have px := projectKeep cur hx hy (w.earlier (by omega) lx) (w.earlier (by omega) ly)
        (sym _ ge x y)
      have py := projectKeep cur hy hx (w.earlier (by omega) ly) (w.earlier (by omega) lx)
        (sym _ ge y x)
      rw [run _ ge x y lx ly ne]
      simp [combinedStep, px, py, xy, yx, update, dial x y lx, dial y x ly]
    refine ⟨a.next, ord.next, cur, ?_, now, installed ord acc cur pos budget wide old now step⟩
    exact classifyNext cur same (links _) (calls _)
      (fun x _ => observe _ ge x) (fun x y _ => dial x y)
      (fun x _ => record _ ge x) (simple _ ge) step

open Mesh.Admission

/-- Call every larger archived ID once. The receiver takes the largest
`r+k` smaller callers from its own side. Keep those links for one more
transition while the first repair packets travel. The live list describes
successful callers for analysis, not a directory supplied to the receiver. -/
theorem archiveBands {W k : Nat} (pos : 0 < W) (budget : w.Budget e W k)
    (ord : Sorted s) (A : Nat → List Nat) (live : List Nat) (nd : live.Nodup)
    (exactLive : ∀ x, x ∈ live ↔ side x ∧ w.live t x)
    (archive : ∀ u ∈ live, ∀ v ∈ live, v ∈ A u ↔ u < v)
    (install : ∀ u ∈ live, ∀ v ∈ live, admit (inbox A live v) (r+k) u →
      e t u v ∧ e t v u)
    (retain : ∀ i j, i < j → j < s.next.n → s.back j ≤ s.back i + (r+k) →
      s.graph e (s.back i) (s.back j) → s.next.graph e i j) :
    covers (s.graph e) s.n (r+k) ∧ covers (s.next.graph e) s.next.n r := by
  have mem : ∀ i, i < s.n → s.name i ∈ live := fun i hi =>
    (exactLive _).mpr ((s.members _).mp ⟨i, hi, rfl⟩)
  have first : covers (s.graph e) s.n (r+k) := by
    intro i j ij hj near
    have hi : i < s.n := by omega
    apply install _ (mem i hi) _ (mem j hj)
    apply (band A live archive _ _ _ (mem j hj)).mpr
    refine ⟨mem i hi, ord i j ij hj, ?_⟩
    let mid := live.filter fun z => z < s.name j && s.name i < z
    have sub : mid ⊆ (List.range' (i+1) (j-i-1)).map s.name := by
      intro z hz
      simp only [mid, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hz
      obtain ⟨a, ha, rfl⟩ := (s.members z).mpr ((exactLive z).mp hz.1)
      have lo : i < a := by
        rcases Nat.lt_trichotomy i a with h|h|h
        · exact h
        · subst a; omega
        · have := ord a i h hi; omega
      have up : a < j := by
        rcases Nat.lt_trichotomy a j with h|h|h
        · exact h
        · subst a; omega
        · have := ord j a h ha; omega
      exact List.mem_map.mpr ⟨a, List.mem_range'.mpr ⟨a-(i+1), by omega, by simp; omega⟩, rfl⟩
    have len := (show mid.Nodup from nd.filter _).length_le_of_subset sub
    rw [List.length_map, List.length_range'] at len
    change mid.length < r+k
    omega
  refine ⟨first, ?_⟩
  intro i j ij hj near
  have hi : i < s.next.n := by omega
  have bound : s.back j ≤ s.back i + (r+k) :=
    liftNear (s.wave pos budget) first i j ij hj (by omega)
  obtain ⟨p,q⟩ := first _ _ (s.mono i j ij hj) (s.bound j hj) bound
  exact retain i j ij hj bound ⟨p,q⟩

/-- Closing during admission could veto a successful call on an inherited
edge. On the following transition both endpoints can already discard links
outside their local `r+k` lists. The first repair packet still uses radius
`r`; using that smaller radius for retention could lose a needed backup. -/
theorem archiveSeed {W k : Nat} (pos : 0 < W) (budget : w.Budget e W k)
    {a : Roster w side (t+1)} (ord : Sorted a)
    (book : Nat → List Nat) (links : Nat → Nat → List Nat)
    (known : ∀ x y, side x → w.live (t+1) x → w.live (t+1) y → (y ∈ book x ↔ side y))
    (live : List Nat) (nd : live.Nodup)
    (members : ∀ x, x ∈ live ↔ side x ∧ w.live (t+1) x)
    (openRound : let calls := fun x => (book x).filter (fun y => x < y)
                 ∀ x ∈ live, ∀ y ∈ live, e (t+1) x y ↔ e t x y ∨
                   admit (inbox calls live y) (r+k) x ∨ admit (inbox calls live x) (r+k) y)
    (trimRound : let keep := fun x => packet (r+k) x (ns (t+1) x)
                 ∀ x y, side x → side y → w.live (t+2) x → w.live (t+2) y →
                   (e (t+2) x y ↔ e (t+1) x y ∧ y ∈ keep x ∧ x ∈ keep y))
    (observe : ∀ u, t+1 ≤ u → u ≤ t+2 → ∀ x, side x → w.live u x →
      (links u x).Nodup ∧ ∀ y, y ∈ links u x ↔ w.live u y ∧ e u x y ∧ e u y x)
    (record : ∀ u, t+1 ≤ u → u ≤ t+2 → ∀ x, side x → w.live u x →
      ns u x = (links u x).filter (book x).contains) :
    Sorted a ∧ Accurate a e ns ∧ Accurate a.next e ns ∧
      covers (a.graph e) a.n r ∧ covers (a.next.graph e) a.next.n r := by
  let calls := fun x => (book x).filter (fun y => x < y)
  have upward : ∀ x ∈ live, ∀ y ∈ live, y ∈ calls x ↔ x < y := by
    intro x hx y hy
    obtain ⟨sx,lx⟩ := (members x).mp hx
    obtain ⟨sy,ly⟩ := (members y).mp hy
    simp [calls, known x y sx lx ly, sy]
  have acc : Accurate a e ns := archiveStart _ book (observe _ (by omega) (by omega)) known
    (record _ (by omega) (by omega))
  obtain ⟨first, second⟩ := archiveBands (r := r) pos budget ord calls live nd members upward
    (fun x hx y hy h => ⟨(openRound x hx y hy).mpr (.inr (.inl h)),
      (openRound y hy x hx).mpr (.inr (.inr h))⟩)
    (by
      intro i j ij hj bound edge
      have hi := Nat.lt_trans ij hj
      have lt := a.mono i j ij hj
      have xi := a.bound i hi
      have yj := a.bound j hj
      have p := listed ord acc xi yj edge (r := r+k) (by omega) (by omega)
      have q := listed ord acc yj xi ⟨edge.2,edge.1⟩ (r := r+k) (by omega) (by omega)
      obtain ⟨si,li⟩ := (a.next.members _).mp ⟨i, hi, rfl⟩
      obtain ⟨sj,lj⟩ := (a.next.members _).mp ⟨j, hj, rfl⟩
      exact ⟨(trimRound _ _ si sj li lj).mpr ⟨edge.1,p,q⟩,
        (trimRound _ _ sj si lj li).mpr ⟨edge.2,q,p⟩⟩)
  refine ⟨ord, acc, ?_, ?_, second⟩
  · exact archiveStart _ book (observe _ (by omega) (by omega))
      (fun x y sx lx ly => known x y sx (w.earlier (by omega) lx) (w.earlier (by omega) ly))
      (record _ (by omega) (by omega))
  · exact fun i j ij hj near => first i j ij hj (by omega)

end Mesh.Band.Roster