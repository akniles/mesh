import MeshProtocol.Flood

namespace MeshProtocol.Splice

variable {α : Type}

/-- Insert the remote segment after `j` entries, stopping at the local horizon. -/
def insertAtCut : Nat → Nat → List α → List α → List α
  | 0, _, _, _ => []
  | n+1, 0, xs, ys => (ys ++ xs).take (n+1)
  | _+1, _+1, [], _ => []
  | n+1, j+1, x::xs, ys => x :: insertAtCut n j xs ys

private theorem front (xs ys : List α) (n b a : Nat) (h : n ≤ b) (g : n ≤ a) :
    (ys.take b ++ xs.take a).take n = (ys ++ xs).take n := by
  induction n generalizing b ys with
  | zero => simp
  | succ n ih =>
    cases ys with
    | nil => simp [List.take_take, Nat.min_eq_left g]
    | cons y ys =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.take_succ_cons, List.cons_append]
        rw [ih ys b (by omega) (by omega)]

/-- In either direction the old view splits into the segment before the cut
and the wraparound segment. No remote length or global position is needed. -/
theorem exactView (pre post remote : List α) (n b : Nat) (h : n ≤ b) :
    insertAtCut n pre.length ((pre ++ post).take n) (remote.take b) =
      (pre ++ remote ++ post).take n := by
  induction pre generalizing n with
  | nil =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.length_nil, List.nil_append, insertAtCut]
      exact front post remote (n+1) b (n+1) h (by omega)
  | cons x pre ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.length_cons, List.cons_append, List.take_succ_cons, insertAtCut]
      rw [ih n (by omega)]

/-- A surviving observer retains enough of a frozen prefix over an epoch.
`row t` lists the still present entries, all linked until the last transition. -/
theorem reserve (row : Nat → List α) (k n : Nat)
    (loss : ∀ t < n, (row t).length ≤ (row (t+1)).length + k) :
    (row 0).length ≤ (row n).length + n*k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (fun t ht => loss t (by omega))
    have := loss n (by omega)
    rw [Nat.succ_mul]
    omega

/-- On an arc longer than direct coverage `h`, offsets `d-h` through `h`
are common neighbors. Count their losses at the surviving introducer. -/
theorem relay (H h k d : Nat) (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (far : h < d) (near : d ≤ H) (row : Nat → List Nat)
    (start : (row 0).length = h+1-(d-h))
    (loss : ∀ t < 4, (row t).length ≤ (row (t+1)).length + k)
    (inside : ∀ i ∈ row 4, d-h ≤ i ∧ i ≤ h) :
    ∃ i ∈ row 4, 0 < i ∧ i < d ∧ i ≤ h ∧ d-i ≤ h := by
  have := reserve row k 4 loss
  cases e : row 4 with
  | nil => rw [e, List.length_nil] at this; omega
  | cons i rest =>
    have hi := inside i (by simp [e])
    exact ⟨i, by simp, by omega⟩

/-- A midpoint surviving the whole epoch can charge losses on both ends
of a long local prefix, even when the reader cannot see its far end. -/
theorem midpoint (H h k d : Nat) (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (far : h < d) (near : d ≤ H) (row : Nat → List Nat)
    (start : (row 0).length = h+1-(d-h))
    (loss : ∀ t < 5, (row t).length ≤ (row (t+1)).length + k)
    (inside : ∀ i ∈ row 5, d-h ≤ i ∧ i ≤ h) :
    ∃ i ∈ row 5, ∀ j ≤ d, i-j ≤ h ∧ j-i ≤ h := by
  have := reserve row k 5 loss
  cases e : row 5 with
  | nil => rw [e, List.length_nil] at this; omega
  | cons i rest =>
    have hi := inside i (by simp [e])
    exact ⟨i, by simp, fun j hj => by omega⟩

private theorem stopAtSelf [DecidableEq α] (x : α) (rest wrap : List α)
    (b : Nat) (fresh : x ∉ rest) :
    (((rest ++ x :: wrap).take b).takeWhile (· != x)) = rest.take b := by
  induction rest generalizing b with
  | nil => cases b <;> simp
  | cons y ys ih =>
    simp at fresh
    cases b with
    | zero => simp
    | succ b => simp [Ne.symm fresh.1, ih b fresh.2]

/-- The prefix through a responding peer and its same-direction packet
recover the frozen view, even when the packet crosses the reader. -/
theorem extendView [DecidableEq α] (x : α) (through rest wrap : List α)
    (H h k b : Nat) (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (reply : h ≤ through.length + k) (packet : 11*k ≤ b) (fresh : x ∉ rest) :
    (through ++ (((rest ++ x :: wrap).take b).takeWhile (· != x))).take H =
      (through ++ rest).take H := by
  rw [stopAtSelf x rest wrap b fresh]
  have cap : H ≤ through.length + b := by omega
  clear reply radius width
  induction through generalizing H with
  | nil => simp at cap; simp [List.take_take, Nat.min_eq_left cap]
  | cons y ys ih =>
    cases H with
    | zero => simp
    | succ n =>
      simp only [List.cons_append, List.take_succ_cons]
      simp at cap
      exact congrArg (List.cons y) (ih n (by omega))

private theorem lastPacket (received : α → Prop) (xs : List α) :
    (∀ y ∈ xs, ¬ received y) ∨ ∃ pre y tail, xs = pre ++ y :: tail ∧
      received y ∧ ∀ z ∈ tail, ¬ received z := by
  classical
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases ih with none | ⟨pre, y, tail, eq, hy, ht⟩
    · by_cases hx : received x
      · exact Or.inr ⟨[], x, xs, rfl, hx, none⟩
      · left; simp [hx]; exact none
    · exact Or.inr ⟨x :: pre, y, tail, by rw [eq]; rfl, hy, ht⟩

/-- A reader surviving the exchange can extend its view from its farthest
reply. Silence is possible only for a short view. The window covers the
whole graph, not just the links used for this direction. -/
theorem replyBound {w : Mesh.World α} {E : Nat → α → α → Prop}
    {W k t : Nat} (pos : 0 < W) (budget : w.Budget E W k)
    (x : α) (xs : List α) (unique : xs.Nodup) (reader : w.live (t+1) x)
    (linked : ∀ y ∈ xs, w.live t y ∧ E t x y)
    (received : α → Prop) (delivery : ∀ y ∈ xs, w.live (t+1) y → received y) :
    ((∀ y ∈ xs, ¬ received y) ∧ xs.length ≤ k) ∨
    ∃ pre y tail, xs = pre ++ y :: tail ∧ received y ∧
      (∀ z ∈ tail, ¬ received z) ∧ xs.length ≤ (pre ++ [y]).length + k := by
  obtain ⟨lost, size, charge⟩ := budget x t
  have count (ys : List α) (sub : ys ⊆ xs) (nd : ys.Nodup)
      (silent : ∀ y ∈ ys, ¬ received y) : ys.length ≤ k := by
    apply Nat.le_trans (nd.length_le_of_subset (l₂ := lost) _) size
    intro y hy
    obtain ⟨live, edge⟩ := linked y (sub hy)
    exact charge t (by omega) (by omega) y (w.earlier (by omega) reader) edge live
      (fun stays => silent y hy (delivery y (sub hy) stays))
  rcases lastPacket received xs with none | ⟨pre, y, tail, eq, hy, silent⟩
  · exact Or.inl ⟨none, count xs (fun _ h => h) unique none⟩
  · right
    refine ⟨pre, y, tail, eq, hy, silent, ?_⟩
    subst xs
    have nd := (List.nodup_append.mp unique).2.1
    have := count tail (by intro z hz; simp [hz]) (List.nodup_cons.mp nd).2 silent
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- Scan from the far end. Silent entries before the chosen sender stay
in the order; silent entries beyond it are replaced by the sender's view. -/
def scan [DecidableEq α] (x : α) (mail : α → Option (List α)) : List α → Option (List α)
  | [] => none
  | y :: ys => match scan x mail ys with
    | some zs => some (y :: zs)
    | none => (mail y).map fun zs => y :: zs.takeWhile (· != x)

private theorem quiet [DecidableEq α] (x : α) (mail : α → Option (List α))
    (xs : List α) (silent : ∀ y ∈ xs, ¬ (mail y).isSome) : scan x mail xs = none := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp at silent
    simp [scan, ih (by simpa using silent.2), silent.1]

private theorem chosen [DecidableEq α] (x : α) (mail : α → Option (List α))
    (pre : List α) (y : α) (tail packet : List α) (got : mail y = some packet)
    (silent : ∀ z ∈ tail, ¬ (mail z).isSome) :
    scan x mail (pre ++ y :: tail) = some ((pre ++ [y]) ++ packet.takeWhile (· != x)) := by
  induction pre with
  | nil => simp [scan, quiet x mail tail silent, got]
  | cons z zs ih => simp [scan, ih]

open Classical in
/-- One exchange suffices to plan the full horizon in the epoch-start order.
`row` is local state in one direction; `suffix` is only a proof witness.
Each linked survivor sends its own prefix in that direction. -/
theorem refresh [DecidableEq α] {w : Mesh.World α} {E : Nat → α → α → Prop}
    {W k t H h : Nat} (pos : 0 < W) (budget : w.Budget E W k)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (x : α) (row suffix : List α) (unique : row.Nodup) (fresh : x ∉ row ++ suffix)
    (coverage : suffix = [] ∨ h ≤ row.length) (reader : w.live (t+1) x)
    (linked : ∀ y ∈ row, w.live t y ∧ E t x y)
    (mail : α → Option (List α))
    (exchange : ∀ pre y tail, row = pre ++ y :: tail →
      ∃ b ≥ 11*k, mail y = if w.live (t+1) y then
        some ((tail ++ suffix ++ x :: pre).take b) else none) :
    ((scan x mail row).getD row).take H = (row ++ suffix).take H := by
  classical
  have delivery (y : α) (hy : y ∈ row) (alive : w.live (t+1) y) : (mail y).isSome := by
    obtain ⟨pre, tail, eq⟩ := List.append_of_mem hy
    obtain ⟨_, _, msg⟩ := exchange pre y tail eq
    simp [msg, alive]
  rcases replyBound pos budget x row unique reader linked (fun y => (mail y).isSome) delivery with
    ⟨silent, small⟩ | ⟨pre, y, tail, eq, got, silent, bound⟩
  · have empty : suffix = [] := coverage.resolve_right (by omega)
    simp [quiet x mail row silent, empty]
  obtain ⟨b, hb, msg⟩ := exchange pre y tail eq
  split at msg
  · rw [eq, chosen x mail pre y tail _ msg silent, Option.getD_some]
    have clean : x ∉ tail ++ suffix := by simp [eq] at fresh; simp [fresh]
    have order : row ++ suffix = (pre ++ [y]) ++ (tail ++ suffix) := by simp [eq]
    rw [eq] at order
    rw [order]
    rcases coverage with empty | long
    · have enough : (tail ++ suffix).length ≤ b := by
        simp [eq] at bound
        simp [empty]; omega
      rw [stopAtSelf x _ _ _ clean, List.take_of_length_le enough]
    · exact extendView x _ _ _ H h k b width radius (by omega) hb clean
  · simp [msg] at got

/-- The first whole epoch after an introduction fits under protection.
A new introduction at the deadline uses either the just-installed state
or the result of one intervening renewal, never a partial epoch. -/
def epochStart (c : Nat) := (c + 4) / 5 * 5

theorem schedule (c : Nat) :
    c ≤ epochStart c ∧ epochStart c % 5 = 0 ∧ epochStart c + 5 ≤ c + 9 ∧
    (epochStart (c + 9) = epochStart c + 5 ∨ epochStart (c + 9) = epochStart c + 10) := by
  unfold epochStart
  omega

/-- A stored direction covers a prefix of the current order. The order
is a proof witness; the device keeps only the row. -/
def Covers (H h : Nat) (row peers : List α) : Prop :=
  ∃ b, h ≤ b ∧ b ≤ H ∧ row = peers.take b

/-- Filter by installed links, not by an online oracle. Agreement with
survival is needed only on planned targets, including the switch round. -/
theorem afterSwitch (peers : List α) (linked alive : α → Bool) (H h : Nat)
    (le : h ≤ H)
    (installed : ∀ y ∈ peers.take H, linked y = alive y)
    (loss : (peers.take H).length ≤ ((peers.take H).filter linked).length + (H-h)) :
    Covers H h ((peers.take H).filter linked) (peers.filter alive) := by
  have eq := List.filter_congr installed
  rw [eq] at loss ⊢
  by_cases short : peers.length ≤ H
  · rw [List.take_of_length_le short]
    exact ⟨H, le, Nat.le_refl _, (List.take_of_length_le
      (Nat.le_trans (List.length_filter_le _ _) short)).symm⟩
  · simp only [List.length_take, Nat.min_eq_left (Nat.le_of_not_ge short)] at loss
    refine ⟨((peers.take H).filter alive).length, by omega, ?_, ?_⟩
    · exact Nat.le_trans (List.length_filter_le _ _) (by simp; omega)
    · conv => rhs; arg 2; rw [← List.take_append_drop H peers, List.filter_append]
      simp

open Classical in
/-- A sender can cap its own row without knowing the recipient's deficit.
Even an empty payload is a reply, distinct from a missing packet. -/
theorem renewCapped [DecidableEq α] {w : Mesh.World α} {E : Nat → α → α → Prop}
    {W k t H h : Nat} (cap : Nat) (enough : 11*k ≤ cap)
    (pos : 0 < W) (budget : w.Budget E W k)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (x : α) (peers : List α) (unique : (x :: peers).Nodup)
    (state : α → List α) (localRow : Covers H h (state x) peers)
    (others : ∀ pre y post, peers = pre ++ y :: post →
      Covers H h (state y) (post ++ x :: pre))
    (reader : w.live (t+1) x)
    (linked : ∀ y ∈ state x, w.live t y ∧ E t x y) :
    let mail := fun y => if E t x y ∧ w.live (t+1) y then some ((state y).take cap) else none
    ((scan x mail (state x)).getD (state x)).take H = peers.take H := by
  obtain ⟨b, hb, _, row⟩ := localRow
  have splitRow : state x ++ peers.drop b = peers := by rw [row, List.take_append_drop]
  obtain ⟨fresh, nd⟩ := List.nodup_cons.mp unique
  rw [← splitRow] at fresh nd
  intro mail
  refine (refresh pos budget width radius x (state x) (peers.drop b)
    (List.nodup_append.mp nd).1 fresh ?_ reader linked mail ?_).trans (by rw [splitRow])
  · by_cases small : peers.length ≤ b
    · exact Or.inl (List.drop_eq_nil_of_le small)
    · right; rw [row, List.length_take]; omega
  · intro pre y tail eq
    have edge := (linked y (by simp [eq])).2
    obtain ⟨a, ha, _, packet⟩ := others pre y (tail ++ peers.drop b)
      (splitRow.symm.trans (by simp [eq]))
    exact ⟨min cap a, by omega, by simp [mail, edge, packet, List.take_take]⟩

open Classical in
/-- The full-row and capped exchanges reconstruct the same frozen order. -/
theorem renew [DecidableEq α] {w : Mesh.World α} {E : Nat → α → α → Prop}
    {W k t H h : Nat} (pos : 0 < W) (budget : w.Budget E W k)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (x : α) (peers : List α) (unique : (x :: peers).Nodup)
    (state : α → List α) (localRow : Covers H h (state x) peers)
    (others : ∀ pre y post, peers = pre ++ y :: post →
      Covers H h (state y) (post ++ x :: pre))
    (reader : w.live (t+1) x)
    (linked : ∀ y ∈ state x, w.live t y ∧ E t x y) :
    let mail := fun y => if E t x y ∧ w.live (t+1) y then some (state y) else none
    ((scan x mail (state x)).getD (state x)).take H = peers.take H := by
  obtain ⟨b, hb, _, row⟩ := localRow
  have splitRow : state x ++ peers.drop b = peers := by rw [row, List.take_append_drop]
  obtain ⟨fresh, nd⟩ := List.nodup_cons.mp unique
  rw [← splitRow] at fresh nd
  intro mail
  refine (refresh pos budget width radius x (state x) (peers.drop b)
    (List.nodup_append.mp nd).1 fresh ?_ reader linked mail ?_).trans (by rw [splitRow])
  · by_cases small : peers.length ≤ b
    · exact Or.inl (List.drop_eq_nil_of_le small)
    · right; rw [row, List.length_take]; omega
  · intro pre y tail eq
    have edge := (linked y (by simp [eq])).2
    obtain ⟨a, ha, _, packet⟩ := others pre y (tail ++ peers.drop b)
      (splitRow.symm.trans (by simp [eq]))
    exact ⟨a, by omega, by simp [mail, edge, packet]⟩

private theorem inPrefix (pre post : List α) (y : α) (H : Nat) (fresh : y ∉ pre) :
    y ∈ (pre ++ y :: post).take H ↔ pre.length < H := by
  induction pre generalizing H with
  | nil => cases H <;> simp
  | cons a pre ih =>
    simp at fresh
    cases H with
    | zero => simp
    | succ n => simp [fresh.1, ih n fresh.2]

/-- Read the same frozen cycle in both directions. -/
def wants (H : Nat) (row : List α) (y : α) : Prop :=
  y ∈ row.take H ∨ y ∈ row.reverse.take H

theorem reciprocal (pre post : List α) (x y : α) (H : Nat)
    (unique : (x :: (pre ++ y :: post)).Nodup) :
    wants H (pre ++ y :: post) y ↔ wants H (post ++ x :: pre) x := by
  obtain ⟨hx, nd⟩ := List.nodup_cons.mp unique
  have hy : y ∉ pre := fun mem => (List.nodup_append.mp nd).2.2 y mem y (by simp) rfl
  have hz := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  simp at hx
  simp only [wants, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append]
  rw [inPrefix pre post y H hy, inPrefix post pre x H hx.2.2,
    inPrefix post.reverse pre.reverse y H (by simpa using hz),
    inPrefix pre.reverse post.reverse x H (by simpa using hx.1)]
  simp [or_comm]

/-- Each reader computes its two prefixes independently. The cycle is a
proof witness, not an input to the call decision. -/
def Plans (H : Nat) (xs : List α) (alive : α → Bool) (f b : α → List α) : Prop :=
  ∀ pre x post, xs = pre ++ x :: post → alive x = true →
    f x = (post ++ pre).take H ∧ b x = (pre.reverse ++ post.reverse).take H

theorem Plans.agree {H : Nat} {xs : List α} {alive : α → Bool} {f b : α → List α}
    (plans : Plans H xs alive f b) (unique : xs.Nodup)
    {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (ax : alive x = true) (ay : alive y = true) :
    (y ∈ f x ∨ y ∈ b x) ↔ (x ∈ f y ∨ x ∈ b y) := by
  have atReader : ∀ a z c, xs = a ++ z :: c → alive z = true → ∀ u,
      (u ∈ f z ∨ u ∈ b z) ↔ wants H (c ++ a) u := by
    intro a z c eq az u
    obtain ⟨hf, hb⟩ := plans a z c eq az
    simp only [hf, hb, wants, List.reverse_append]
  obtain ⟨a, c, eq⟩ := List.append_of_mem hx
  rw [eq] at hy unique
  rcases List.mem_append.mp hy with ha | hc
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
    rw [atReader _ _ _ eq ax, atReader p y (q ++ x :: c) (by simp [eq]) ay]
    have nd := List.perm_append_comm.nodup unique
    simpa only [List.append_assoc, List.cons_append] using
      reciprocal (c ++ p) q x y H (by simpa using nd)
  · rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hc
    rw [atReader _ _ _ eq ax, atReader (a ++ x :: p) y q (by simp [eq]) ay]
    have nd := List.perm_append_comm.nodup unique
    simpa only [List.append_assoc, List.cons_append] using
      reciprocal p (q ++ a) x y H (by simpa using nd)

/-- Even for a caller outside the receiver's network, any positive
selection puts both endpoints on the selecting reader's cycle. -/
theorem mutualTargets {H : Nat} {alive : α → Bool} {f b : α → List α}
    (cycles : ∀ x, alive x = true → ∃ xs : List α,
      x ∈ xs ∧ xs.Nodup ∧ Plans H xs alive f b)
    (choose : α → α → Bool) (targets : ∀ x y, choose x y = true ↔ x ≠ y ∧ (y ∈ f x ∨ y ∈ b x))
    {x y : α} (ax : alive x = true) (ay : alive y = true) : choose y x = choose x y := by
  have back : ∀ u v, alive u = true → alive v = true →
      choose u v = true → choose v u = true := by
    intro u v au av picked
    obtain ⟨xs, hu, nd, plans⟩ := cycles u au
    obtain ⟨ne, mem⟩ := (targets u v).mp picked
    have hv : v ∈ xs := by
      obtain ⟨p, q, eq⟩ := List.append_of_mem hu
      obtain ⟨hf, hb⟩ := plans p u q eq au
      rw [hf, hb] at mem
      rw [eq]
      rcases mem with a | a <;> have sub := List.mem_of_mem_take a <;>
        simp at sub ⊢ <;> grind
    exact (targets v u).mpr ⟨ne.symm, (plans.agree nd hu hv au av).mp mem⟩
  exact Bool.eq_iff_iff.mpr ⟨back y x ay ax, back x y ax ay⟩

/-- Count distinct partners in both directions together before the switch.
Outgoing targets may already be offline. Incoming callers only need to be
alive at decision time, not at delivery. -/
theorem partnerPeak {H : Nat} {alive : α → Bool} {f b : α → List α}
    (cycles : ∀ x, alive x = true → ∃ xs : List α,
      x ∈ xs ∧ xs.Nodup ∧ Plans H xs alive f b)
    {x : α} (ax : alive x = true) (partners : List α) (nd : partners.Nodup)
    (source : ∀ y ∈ partners, (y ∈ f x ∨ y ∈ b x) ∨
      (alive y = true ∧ (x ∈ f y ∨ x ∈ b y))) : partners.length ≤ 2 * H := by
  obtain ⟨xs, hx, _, plans⟩ := cycles x ax
  obtain ⟨p, q, eq⟩ := List.append_of_mem hx
  obtain ⟨hf, hb⟩ := plans p x q eq ax
  have sub : partners ⊆ f x ++ b x := by
    intro y hy
    apply List.mem_append.mpr
    rcases source y hy with out | ⟨ay, incoming⟩
    · exact out
    classical
    by_cases same : y = x
    · exact same ▸ incoming
    let pick := fun u v => decide (u ≠ v ∧ (v ∈ f u ∨ v ∈ b u))
    have agree := mutualTargets cycles pick (by simp [pick]) ax ay
    have out : pick x y = true := agree ▸ (show pick y x = true from
      decide_eq_true ⟨same, incoming⟩)
    exact (of_decide_eq_true out).2
  have bound := nd.length_le_of_subset sub
  rw [List.length_append, hf, hb, List.length_take, List.length_take] at bound
  omega

/-- Both survivors accept every call. Closures apply to old links only. -/
def switchLink (old live left right : Bool) : Bool :=
  let close := fun p => old && !p
  let call := fun p => !old && p
  live && !(close left) && !(close right) && (old || call left || call right)

open Classical in
/-- The order is used only to justify the two local decisions. The other
endpoint needs a correct plan only if it survives the switch. -/
theorem installed (pre post : List α) (x y : α) (H : Nat)
    (unique : (x :: (pre ++ y :: post)).Nodup) (old live left right : Bool)
    (localPlan : left = true ↔ wants H (pre ++ y :: post) y)
    (remotePlan : live = true → (right = true ↔ wants H (post ++ x :: pre) x)) :
    switchLink old live left right = (live && left) := by
  cases live with
  | false => simp [switchLink]
  | true =>
    have agree := (localPlan.trans (reciprocal pre post x y H unique)).trans
      (remotePlan rfl).symm
    cases left <;> cases right <;> cases old <;> simp_all [switchLink]

open Classical in
/-- Charge a frozen set to one surviving observer. The last transition
uses the links before the switch, not the new targets. The observer may
itself occur in the list and needs no self-link. -/
theorem starLoss {w : Mesh.World α} {E : Nat → α → α → Prop}
    {W k t n : Nat} (pos : 0 < W) (budget : w.Budget E W k)
    (x : α) (xs : List α) (unique : xs.Nodup) (reader : w.live (t+n) x)
    (start : ∀ y ∈ xs, w.live t y)
    (kept : ∀ i < n, ∀ y ∈ xs, y ≠ x → w.live (t+i) y → E (t+i) x y) :
    xs.length ≤ (xs.filter fun y => decide (w.live (t+n) y)).length + n*k := by
  let row := fun i => xs.filter fun y => decide (w.live (t+i) y)
  have init : row 0 = xs := List.filter_eq_self.mpr fun y hy => decide_eq_true (start y hy)
  apply Nat.le_trans (Nat.le_of_eq (congrArg List.length init.symm))
  apply reserve row k n
  intro i hi
  obtain ⟨lost, size, charge⟩ := budget x (t+i)
  have sub : row i ⊆ row (i+1) ++ lost := by
    intro y hy
    obtain ⟨mem, alive⟩ := List.mem_filter.mp hy
    have now := of_decide_eq_true alive
    apply List.mem_append.mpr
    by_cases next : w.live (t+i+1) y
    · exact Or.inl (List.mem_filter.mpr ⟨mem, decide_eq_true (by rwa [← Nat.add_assoc])⟩)
    have ne : y ≠ x := fun eq => next (eq.symm ▸ w.earlier (by omega) reader)
    exact Or.inr (charge (t+i) (by omega) (by omega) y (w.earlier (by omega) reader)
      (kept i hi y mem ne now) now next)
  have nd : (row i).Nodup := unique.filter _
  have bound := nd.length_le_of_subset sub
  rw [List.length_append] at bound
  omega

open Classical in
/-- For a long arc, only the overlap needs direct links to the origin.
Each candidate there covers the whole arc. Select a witness in the proof,
not in the protocol, so no prediction of departures is necessary. -/
theorem arcLoss {w : Mesh.World α} {E : Nat → α → α → Prop}
    {W k t : Nat} (pos : 0 < W) (budget : w.Budget E W k)
    (x : α) (arc mids : List α) (unique : arc.Nodup) (distinct : mids.Nodup)
    (reader : w.live (t+5) x) (start : ∀ y ∈ arc, w.live t y)
    (sub : mids ⊆ arc) (many : 5*k < mids.length)
    (near : ∀ i < 5, ∀ y ∈ mids, y ≠ x → w.live (t+i) y → E (t+i) x y)
    (span : ∀ z ∈ mids, ∀ i < 5, w.live (t+i) z →
      ∀ y ∈ arc, y ≠ z → w.live (t+i) y → E (t+i) z y) :
    arc.length ≤ (arc.filter fun y => decide (w.live (t+5) y)).length + 5*k := by
  have bound := starLoss pos budget x mids distinct reader (fun y hy => start y (sub hy)) near
  have nonempty : (mids.filter fun y => decide (w.live (t+5) y)) ≠ [] := by
    intro empty
    rw [empty, List.length_nil] at bound
    omega
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨mem, alive⟩ := List.mem_filter.mp hz
  have live := of_decide_eq_true alive
  exact starLoss pos budget z arc unique live start
    (fun i hi => span z mem i hi (w.earlier (by omega) live))

/-- The first four rounds leave surviving links alone. No constraint
on the fifth successor is needed to charge the last departures. -/
def Hold (w : Mesh.World α) (E : Nat → α → α → Prop) (t : Nat) : Prop :=
  ∀ i < 4, ∀ x y, E (t+i) x y → w.live (t+i+1) x → w.live (t+i+1) y → E (t+i+1) x y

theorem Hold.untilSwitch {w : Mesh.World α} {E : Nat → α → α → Prop} {t : Nat}
    (keep : Hold w E t) {x y : α} (edge : E t x y) (i : Nat) (hi : i < 5)
    (a : w.live (t+i) x) (b : w.live (t+i) y) : E (t+i) x y := by
  induction i with
  | zero => exact edge
  | succ i ih =>
    exact keep i (by omega) x y (ih (by omega) (w.earlier (by omega) a)
      (w.earlier (by omega) b)) a b

open Classical in
/-- One side of a frozen plan, in either reading direction. Only the
initial band and ordinary retention matter. The origin may be the first
entry of the arc, as in a reversed remote segment. -/
theorem bandLoss {w : Mesh.World α} {E : Nat → α → α → Prop}
    {W k t H h : Nat} (pos : 0 < W) (budget : w.Budget E W k) (keep : Hold w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (x : α) (arc : List α) (unique : arc.Nodup) (size : arc.length ≤ H)
    (reader : w.live (t+5) x) (start : ∀ y ∈ arc, w.live t y)
    (near : ∀ y ∈ arc.take h, y ≠ x → E t x y)
    (band : ∀ i j (a : i < arc.length) (b : j < arc.length),
      i ≤ j+h → j ≤ i+h → arc[j] ≠ arc[i] → E t arc[i] arc[j]) :
    arc.length ≤ (arc.filter fun y => decide (w.live (t+5) y)).length + 5*k := by
  by_cases short : arc.length ≤ h
  · rw [List.take_of_length_le short] at near
    exact starLoss pos budget x arc unique reader start fun i hi y hy ne =>
      keep.untilSwitch (near y hy ne) i hi (w.earlier (by omega) reader)
  let mids := (arc.take h).drop (arc.length-h)
  have sub : mids.Sublist (arc.take h) := List.drop_sublist _ _
  have all := sub.trans (List.take_sublist h arc)
  have many : 5*k < mids.length := by
    simp only [mids, List.length_drop, List.length_take]
    omega
  apply arcLoss pos budget x arc mids unique (unique.sublist all) reader start all.subset many
  · exact fun i hi y hy ne => keep.untilSwitch (near y (sub.subset hy) ne) i hi
      (w.earlier (by omega) reader)
  intro z hz r hr live y hy ne now
  apply keep.untilSwitch _ r hr live now
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hz
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  unfold mids at eq hi
  rw [List.getElem_drop, List.getElem_take] at eq
  rw [List.length_drop, List.length_take] at hi
  subst z
  exact band _ _ _ hj (by omega) (by omega) ne

open Classical in
/-- Initial links for one contiguous piece of the old cycle. -/
structure Piece (w : Mesh.World α) (E : Nat → α → α → Prop) (t h : Nat)
    (x : α) (arc : List α) : Prop where
  unique : arc.Nodup
  reader : w.live (t+5) x
  start : ∀ y ∈ arc, w.live t y
  near : ∀ y ∈ arc.take h, y ≠ x → E t x y
  band : ∀ i j (a : i < arc.length) (b : j < arc.length),
    i ≤ j+h → j ≤ i+h → arc[j] ≠ arc[i] → E t arc[i] arc[j]

open Classical in
/-- A short remote segment can split the local contribution in two.
Rejoin those parts before charging losses to avoid paying twice. -/
theorem spliceReserve {w : Mesh.World α} {E : Nat → α → α → Prop}
    {W k t H h : Nat} (pos : 0 < W) (budget : w.Budget E W k) (keep : Hold w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (x z : α) (peers pre remote post : List α) (linked : α → Bool)
    (split : peers.take H = pre ++ remote ++ post)
    (home : Piece w E t h x (pre ++ post)) (away : Piece w E t h z remote)
    (links : ∀ y ∈ peers.take H, linked y = decide (w.live (t+5) y)) :
    Covers H h ((peers.take H).filter linked) (peers.filter fun y => decide (w.live (t+5) y)) := by
  apply afterSwitch _ _ _ _ _ (by omega) links
  rw [List.filter_congr links, split]
  have len := congrArg List.length split
  simp only [List.length_take, List.length_append] at len
  have a := bandLoss pos budget keep width radius x (pre ++ post) home.unique
    (by rw [List.length_append]; omega) home.reader home.start home.near home.band
  have b := bandLoss pos budget keep width radius z remote away.unique
    (by omega) away.reader away.start away.near away.band
  simp only [List.filter_append, List.length_append] at a ⊢
  omega

theorem Piece.take {w : Mesh.World α} {E : Nat → α → α → Prop} {t h : Nat}
    {x : α} {arc : List α} (p : Piece w E t h x arc) (n : Nat) :
    Piece w E t h x (arc.take n) := by
  refine ⟨p.unique.sublist (List.take_sublist _ _), p.reader,
    fun y hy => p.start y (List.mem_of_mem_take hy), ?_, ?_⟩
  · intro y hy
    rw [List.take_take, Nat.min_comm, ← List.take_take] at hy
    exact p.near y (List.mem_of_mem_take hy)
  intro i j a b ij ji
  rw [List.length_take] at a b
  simp only [List.getElem_take]
  exact p.band i j (by omega) (by omega) ij ji

open Classical in
/-- The two original orders suffice for reserve accounting. The device
uses only truncated plans, even when the remote segment fits entirely. -/
theorem insertedReserve {w : Mesh.World α} {E : Nat → α → α → Prop}
    {W k t H h : Nat} (pos : 0 < W) (budget : w.Budget E W k) (keep : Hold w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (x z : α) (pre remote post : List α) (linked : α → Bool)
    (home : Piece w E t h x (pre ++ post)) (away : Piece w E t h z remote)
    (links : ∀ y ∈ insertAtCut H pre.length ((pre ++ post).take H) (remote.take H),
      linked y = decide (w.live (t+5) y)) :
    Covers H h ((insertAtCut H pre.length ((pre ++ post).take H) (remote.take H)).filter linked)
      ((pre ++ remote ++ post).filter fun y => decide (w.live (t+5) y)) := by
  rw [exactView pre post remote H H (by omega)] at links ⊢
  let rest := H - pre.length - remote.length
  have localPart : Piece w E t h x (pre.take H ++ post.take rest) := by
    have p := home.take (min H pre.length + rest)
    rw [List.take_append, show min H pre.length + rest - pre.length = rest by
      unfold rest; omega] at p
    by_cases small : H ≤ pre.length
    · rw [show min H pre.length + rest = H by unfold rest; omega] at p
      exact p
    rw [List.take_of_length_le (show pre.length ≤ min H pre.length + rest by omega)] at p
    rw [List.take_of_length_le (by omega : pre.length ≤ H)]
    exact p
  refine spliceReserve pos budget keep width radius x z _ (pre.take H) _ (post.take rest)
    linked ?_ localPart (away.take (H - pre.length)) links
  simp only [List.append_assoc, List.take_append, rest]

/-- A cycle written from the cut, in either reading direction. The whole
order is a proof witness; each device stores only its own prefix. -/
structure CycleRows (w : Mesh.World α) (E : Nat → α → α → Prop) (t H h : Nat)
    (row : α → List α) (xs : List α) : Prop where
  unique : xs.Nodup
  live : ∀ y ∈ xs, w.live t y
  cover : ∀ i (a : i < xs.length),
    Covers H h (row xs[i]) (xs.drop (i+1) ++ xs.take i)
  linked : ∀ x ∈ xs, ∀ y ∈ row x, E t x y
  symm : ∀ x y, E t x y → E t y x

namespace CycleRows
variable {w : Mesh.World α} {E : Nat → α → α → Prop} {t H h : Nat}
  {row : α → List α} {xs : List α}

theorem ahead (c : CycleRows w E t H h row xs) (i j : Nat)
    (a : i < xs.length) (b : j < xs.length) (lt : i < j) (close : j ≤ i+h) :
    E t xs[i] xs[j] := by
  apply c.linked _ (List.getElem_mem a)
  obtain ⟨r, hr, _, eq⟩ := c.cover i a
  rw [eq]
  apply List.mem_iff_getElem.mpr
  refine ⟨j-(i+1), by simp only [List.length_take, List.length_append, List.length_drop]; omega, ?_⟩
  rw [List.getElem_take, List.getElem_append_left (by rw [List.length_drop]; omega),
    List.getElem_drop]
  simp only [show i+1+(j-(i+1)) = j by omega]

/-- The reverse segment starts with the introducer; the forward one ends
with it. Both use the same band, including when the segment is a singleton. -/
theorem segment (c : CycleRows w E t H h row xs) (x : α) (reader : w.live (t+5) x)
    (cut : ∃ rest, xs = x :: rest ∨ xs = rest ++ [x]) : Piece w E t h x xs := by
  refine ⟨c.unique, reader, c.live, ?_, ?_⟩
  · intro y hy ne
    obtain ⟨rest, rfl | rfl⟩ := cut
    · obtain ⟨i, a, eq⟩ := List.mem_iff_getElem.mp hy
      rw [List.getElem_take] at eq
      rw [List.length_take] at a
      subst y
      exact c.ahead 0 i (by simp) (by omega) (by cases i <;> simp_all) (by omega)
    · have a : rest.length < (rest ++ [x]).length := by simp
      obtain ⟨r, hr, _, eq⟩ := c.cover rest.length a
      simp at eq
      apply c.linked x (by simp)
      rw [eq]
      obtain ⟨i, b, e⟩ := List.mem_iff_getElem.mp hy
      rw [List.getElem_take] at e
      simp only [List.length_take, List.length_append, List.length_cons, List.length_nil] at b
      have lt : i < rest.length := by
        apply Classical.byContradiction
        intro hn
        have same : i = rest.length := by omega
        subst i
        simp [ne.symm] at e
      rw [List.getElem_append_left lt] at e
      exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take]; exact e⟩
  intro i j a b ij ji ne
  by_cases lt : i < j
  · exact c.ahead i j a b lt ji
  have diff : j ≠ i := by rintro rfl; exact ne rfl
  exact c.symm _ _ (c.ahead j i b a (by omega) ij)

/-- For the home contribution the reader is excluded, even if the
remote insertion falls inside the retained prefix. -/
theorem home {x : α} (c : CycleRows w E t H h row (xs ++ [x]))
    (reader : w.live (t+5) x) : Piece w E t h x xs := by
  have p := (c.segment x reader ⟨xs, Or.inr rfl⟩).take xs.length
  simpa using p

/-- Mark a fixed slice of the introducer's stored row before any losses. -/
def repeaters (k : Nat) (neighbors : List α) :=
  (neighbors.drop (10*k)).take (4*k+1)

/-- The mark carries the direction and one-based offset j. Slice the frozen
row before testing channels, so intervening losses cannot shift the bounds. -/
def repeatSlice (h k j : Nat) (neighbors : List α) :=
  (neighbors.drop (h-j)).take (10*k)

theorem repeatSlice_length (h k j : Nat) (neighbors : List α) :
    (repeatSlice h k j neighbors).length ≤ 10*k := by
  simp only [repeatSlice, List.length_take]
  omega

/-- If the same relay is marked in both directions, the two offsets
sum to the cycle length. Every reader is already in direct range. -/
theorem doubleMark {k n j r d : Nat} (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (size : n = j+r) (f : j ≤ 14*k+1) (b : r ≤ 14*k+1) :
    d ≤ h ∨ n-d ≤ h := by omega

/-- Every marked offset, not just a specially chosen relay, covers the tail.
Apply to the surviving sender of commonRepeater in the same orientation. -/
theorem repeatSlice_covers {k : Nat} (c : CycleRows w E t H h row xs)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (j d : Nat) (a : j < xs.length) (b : d < xs.length)
    (lo : 10*k < j) (hi : j ≤ 14*k+1) (far : h < d) (near : d ≤ H) :
    xs[d] ∈ repeatSlice h k j (row xs[j]) := by
  obtain ⟨r, hr, _, eq⟩ := c.cover j a
  unfold repeatSlice
  rw [eq]
  apply List.mem_iff_getElem.mpr
  refine ⟨d-(h+1), by simp only [List.length_take, List.length_drop, List.length_append]; omega, ?_⟩
  rw [List.getElem_take, List.getElem_drop, List.getElem_take,
    List.getElem_append_left (by rw [List.length_drop]; omega), List.getElem_drop]
  simp only [show j+1+(h-j+(d-(h+1))) = d by omega]

open Classical in
/-- With the introducer at zero, a single surviving marked neighbor can
reach every distant reader in this direction during the repeat. -/
theorem commonRepeater {W k : Nat} (c : CycleRows w E t H h row xs)
    (pos : 0 < W) (budget : w.Budget E W k) (keep : Hold w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (a : 0 < xs.length) (long : h+1 < xs.length) (src : w.live (t+4) xs[0]) :
    ∃ z ∈ repeaters k (row xs[0]), w.live (t+4) z ∧ E (t+2) xs[0] z ∧
      ∀ d (b : d < xs.length), h < d → d ≤ H → w.live (t+4) xs[d] → E (t+3) z xs[d] := by
  obtain ⟨r, hr, _, eq⟩ := c.cover 0 a
  simp only [List.take_zero, List.append_nil] at eq
  let mids := repeaters k (row xs[0])
  have sub : mids.Sublist xs := by
    unfold mids repeaters
    rw [eq]
    exact (List.take_sublist _ _).trans ((List.drop_sublist _ _).trans
      ((List.take_sublist _ _).trans (List.drop_sublist _ _)))
  have many : 4*k < mids.length := by
    simp only [mids, repeaters, eq, List.length_take, List.length_drop]; omega
  have span : ∀ z ∈ mids, E t xs[0] z ∧
      ∀ d (b : d < xs.length), h < d → d ≤ H → E t z xs[d] := by
    intro z hz
    unfold mids repeaters at hz
    rw [eq] at hz
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hz
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop] at e
    rw [List.length_take] at hi
    subst z
    exact ⟨c.ahead 0 _ a _ (by omega) (by omega),
      fun d b hd dh => c.ahead _ d _ b (by omega) (by omega)⟩
  have bound := starLoss pos budget _ mids (c.unique.sublist sub) src
    (fun z hz => c.live z (sub.subset hz)) (fun i hi z hz _ now =>
      keep.untilSwitch (span z hz).1 i (by omega) (w.earlier (by omega) src) now)
  have ne : (mids.filter fun z => decide (w.live (t+4) z)) ≠ [] := by
    intro empty
    rw [empty, List.length_nil] at bound
    omega
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨mem, alive⟩ := List.mem_filter.mp hz
  have live := of_decide_eq_true alive
  exact ⟨z, mem, live, keep.untilSwitch (span z mem).1 2 (by omega)
    (w.earlier (by omega) src) (w.earlier (by omega) live),
    fun d b hd dh dst => keep.untilSwitch ((span z mem).2 d b hd dh) 3 (by omega)
      (w.earlier (by omega) live) (w.earlier (by omega) dst)⟩

/-- Recover a mark's row index without assuming equal prefix lengths. -/
theorem markIndex {x z : α} {k : Nat} (c : CycleRows w E t H h row (x :: xs))
    (mark : z ∈ repeaters k (row x)) :
    ∃ i, ∃ a : i < xs.length, 10*k ≤ i ∧ i ≤ 14*k ∧ xs[i] = z := by
  obtain ⟨r, _, _, eq⟩ := c.cover 0 (by simp)
  simp at eq
  unfold repeaters at mark
  rw [eq] at mark
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp mark
  rw [List.getElem_take, List.getElem_drop, List.getElem_take] at e
  simp only [List.length_take, List.length_drop] at hi
  exact ⟨10*k+i, by omega, by omega, by omega, e⟩

/-- A relay can suppress a double mark: the introducer already has a
channel to every other reader, including those outside the forward prefix. -/
theorem doubleDirect {x z : α} {k : Nat} {back : α → List α}
    (c : CycleRows w E t H h row (x :: xs))
    (rev : CycleRows w E t H h back (x :: xs.reverse))
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (f : z ∈ repeaters k (row x)) (b : z ∈ repeaters k (back x))
    (d : Nat) (hd : d < xs.length) : E t x xs[d] := by
  obtain ⟨i, ai, _, hi, fi⟩ := c.markIndex f
  obtain ⟨j, aj, _, hj, bj⟩ := rev.markIndex b
  rw [List.getElem_reverse] at bj
  rw [List.length_reverse] at aj
  have diff := List.pairwise_iff_getElem.mp (List.nodup_cons.mp c.unique).2
  have sum : xs.length+1 = (i+1)+(j+1) := by
    rcases Nat.lt_trichotomy i (xs.length-1-j) with lt | eq | gt
    · exact False.elim (diff _ _ ai (by omega) lt (fi.trans bj.symm))
    · omega
    · exact False.elim (diff _ _ (by omega) ai gt (bj.trans fi.symm))
  rcases doubleMark (d := d+1) width radius sum (by omega) (by omega) with near | near
  · exact c.ahead 0 (d+1) (by simp) (by simp [hd]) (by omega) (by omega)
  have edge := rev.ahead 0 (xs.length-1-d+1) (by simp) (by simp; omega) (by omega) (by omega)
  simp only [List.getElem_cons_succ, List.getElem_reverse, show xs.length-1-(xs.length-1-d) = d by omega] at edge
  exact edge

/-- For a surviving reader without a direct channel, the common relay
has just one mark and includes that reader in its local send slice. -/
theorem slicedRelay {x : α} {k W : Nat} {back : α → List α}
    (c : CycleRows w E t H h row (x :: xs))
    (rev : CycleRows w E t H h back (x :: xs.reverse))
    (pos : 0 < W) (budget : w.Budget E W k) (keep : Hold w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (d : Nat) (hd : d < xs.length) (range : d+1 ≤ H)
    (src : w.live (t+4) x) (dst : w.live (t+4) xs[d]) (missing : ¬ E (t+2) x xs[d]) :
    ∃ i, ∃ a : i < xs.length, 10*k ≤ i ∧ i ≤ 14*k ∧
      xs[i] ∈ repeaters k (row x) ∧ xs[i] ∉ repeaters k (back x) ∧
      w.live (t+4) xs[i] ∧ E (t+2) x xs[i] ∧ E (t+3) xs[i] xs[d] ∧
      xs[d] ∈ repeatSlice h k (i+1) (row xs[i]) := by
  have absent : ¬ E t x xs[d] := fun edge => missing (keep.untilSwitch edge 2 (by omega)
    (w.earlier (by omega) src) (w.earlier (by omega) dst))
  have far : h < d+1 := Nat.lt_of_not_ge fun near => absent
    (c.ahead 0 (d+1) (by simp) (by simp [hd]) (by omega) (by omega))
  obtain ⟨z, mark, live, first, next⟩ := c.commonRepeater pos budget keep width radius
    (by simp) (by simp; omega) src
  obtain ⟨i, ai, lo, hi, rfl⟩ := c.markIndex mark
  exact ⟨i, ai, lo, hi, mark, fun b => absent (c.doubleDirect rev width radius mark b d hd),
    live, first, next (d+1) (by simp [hd]) far range dst,
    c.repeatSlice_covers width radius (i+1) (d+1) (by simp [ai]) (by simp [hd])
      (by omega) (by omega) far range⟩

/-- Compute the optional repeat instruction from the source's own rows.
The Boolean selects the first or second row at the recipient. -/
def instruction [DecidableEq α] (k : Nat) (f b : List α) (z : α) : Option (Bool × Nat) :=
  if z ∈ repeaters k f then
    if z ∈ repeaters k b then none else some (true, f.idxOf z + 1)
  else if z ∈ repeaters k b then some (false, b.idxOf z + 1) else none

/-- Receipt for one payload sent with its instruction. Direct recipients
retain it even when the instruction is absent. -/
def slicedReceipt [DecidableEq α] (w : Mesh.World α) (E : Nat → α → α → Prop)
    (t h k : Nat) (row back : α → List α) (x y : α) : Prop :=
  w.live (t+4) x ∧ w.live (t+4) y ∧
    (x = y ∨ E (t+2) x y ∨ ∃ z dir j, E (t+2) x z ∧ w.live (t+4) z ∧
      instruction k (row x) (back x) z = some (dir, j) ∧
      y ∈ repeatSlice h k j (if dir then row z else back z) ∧ E (t+3) z y)

theorem slicedDelivery [DecidableEq α] {x : α} {k W : Nat} {back : α → List α}
    (c : CycleRows w E t H h row (x :: xs))
    (rev : CycleRows w E t H h back (x :: xs.reverse))
    (pos : 0 < W) (budget : w.Budget E W k) (keep : Hold w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (d : Nat) (hd : d < xs.length) (range : d+1 ≤ H)
    (src : w.live (t+4) x) (dst : w.live (t+4) xs[d]) :
    slicedReceipt w E t h k row back x xs[d] := by
  refine ⟨src, dst, Or.inr ?_⟩
  by_cases direct : E (t+2) x xs[d]
  · exact Or.inl direct
  obtain ⟨i, ai, lo, hi, f, b, live, first, last, mem⟩ :=
    c.slicedRelay rev pos budget keep width radius d hd range src dst direct
  refine Or.inr ⟨xs[i], true, i+1, first, live, ?_, mem, last⟩
  obtain ⟨r, hr, _, eq⟩ := c.cover 0 (by simp)
  simp at eq
  have ri : i < (xs.take r).length := by simp; omega
  have nd : (xs.take r).Nodup := (List.nodup_cons.mp c.unique).2.take
  have idx := nd.idxOf_getElem i ri
  rw [List.getElem_take] at idx
  unfold instruction
  rw [ite_eq_left f, ite_eq_right b, eq, idx]

/-- Reception by the end of round four: retain the introducer's own
packet, keep a direct copy, or receive a repeat from a first recipient. -/
def Notice (w : Mesh.World α) (E : Nat → α → α → Prop) (t : Nat) (src dst : α) : Prop :=
  w.live (t+4) src ∧ w.live (t+4) dst ∧
    (src = dst ∨ E (t+2) src dst ∨
      ∃ z, w.live (t+4) z ∧ E (t+2) src z ∧ E (t+3) z dst)

open Classical in
/-- Rotate either reading direction to start at the reader. Include
an introducer exactly at the reverse insertion horizon. Only survival
through the decision snapshot is needed, even for a departing caller. -/
theorem notice {W k : Nat} (c : CycleRows w E t H h row xs)
    (pos : 0 < W) (budget : w.Budget E W k) (keep : Hold w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (d : Nat) (a : 0 < xs.length) (b : d < xs.length) (range : d ≤ H)
    (src : w.live (t+4) xs[d]) (dst : w.live (t+4) xs[0]) :
    Notice w E t xs[d] xs[0] := by
  refine ⟨src, dst, ?_⟩
  by_cases zero : d = 0
  · subst d; exact Or.inl rfl
  right
  by_cases close : d ≤ h
  · exact Or.inl (keep.untilSwitch (c.symm _ _ (c.ahead 0 d a b (by omega) (by omega)))
      2 (by omega) (w.earlier (by omega) src) (w.earlier (by omega) dst))
  right
  let mids := (xs.take (h+1)).drop (d-h)
  have sub : mids.Sublist xs := (List.drop_sublist _ _).trans (List.take_sublist _ _)
  have many : 4*k < mids.length := by
    simp only [mids, List.length_drop, List.length_take]; omega
  have both : ∀ z ∈ mids, E t xs[d] z ∧ E t z xs[0] := by
    intro z hz
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hz
    unfold mids at eq hi
    rw [List.getElem_drop, List.getElem_take] at eq
    rw [List.length_drop, List.length_take] at hi
    subst z
    exact ⟨c.symm _ _ (c.ahead _ d _ b (by omega) (by omega)),
      c.symm _ _ (c.ahead 0 _ a _ (by omega) (by omega))⟩
  have bound := starLoss pos budget _ mids (c.unique.sublist sub) src
    (fun z hz => c.live z (sub.subset hz)) (fun i hi z hz _ now =>
      keep.untilSwitch (both z hz).1 i (by omega) (w.earlier (by omega) src) now)
  have nonempty : (mids.filter fun z => decide (w.live (t+4) z)) ≠ [] := by
    intro empty
    rw [empty, List.length_nil] at bound
    omega
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨mem, alive⟩ := List.mem_filter.mp hz
  have live := of_decide_eq_true alive
  exact ⟨z, live, keep.untilSwitch (both z mem).1 2 (by omega)
    (w.earlier (by omega) src) (w.earlier (by omega) live),
    keep.untilSwitch (both z mem).2 3 (by omega)
    (w.earlier (by omega) live) (w.earlier (by omega) dst)⟩

/-- One local broadcast step. A device keeps its packet and copies each
received packet into the next snapshot. Duplicate copies coalesce. -/
def repeatMail {β : Type} (w : Mesh.World α) (E : Nat → α → α → Prop)
    (s : Nat) (mail : α → β → Prop) (y : α) (p : β) : Prop :=
  w.live (s+1) y ∧ ∃ x, mail x p ∧ w.live (s+1) x ∧ (x = y ∨ E s x y)

/-- The first copy carries a per-recipient flag. Local retention does not
require the flag; forwarding requires a successfully delivered marked copy. -/
def flagged {β : Type} (w : Mesh.World α) (E : Nat → α → α → Prop)
    (t : Nat) (mark : α → α → Prop) (mail : α → β → Prop) (y : α) (p : β) : Prop :=
  w.live (t+4) y ∧ (repeatMail w E (t+2) mail y p ∨
    ∃ z, w.live (t+4) z ∧ E (t+3) z y ∧
      ∃ x, mail x p ∧ w.live (t+3) x ∧ E (t+2) x z ∧ mark x z)

theorem flaggedSubset {β : Type} {mark : α → α → Prop} {mail : α → β → Prop}
    {y : α} {p : β} (got : flagged w E t mark mail y p) :
    repeatMail w E (t+3) (repeatMail w E (t+2) mail) y p := by
  obtain ⟨hy, direct | ⟨z, hz, last, x, sent, hx, first, _⟩⟩ := got
  · exact ⟨hy, y, direct, hy, Or.inl rfl⟩
  · exact ⟨hy, z, ⟨w.earlier (by omega) hz, x, sent, hx, Or.inr first⟩, hz, Or.inr last⟩

/-- Read from the introducer in either orientation. Marks may also
include the other orientation. No uniqueness of the packet is needed. -/
theorem flaggedReach {β : Type} {W k : Nat} (c : CycleRows w E t H h row xs)
    (pos : 0 < W) (budget : w.Budget E W k) (keep : Hold w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (a : 0 < xs.length) (src : w.live (t+4) xs[0])
    (mark : α → α → Prop) (marks : ∀ z ∈ repeaters k (row xs[0]), mark xs[0] z)
    (mail : α → β → Prop) (p : β) (sent : mail xs[0] p)
    (d : Nat) (b : d < xs.length) (range : d ≤ H) (dst : w.live (t+4) xs[d]) :
    flagged w E t mark mail xs[d] p := by
  have early : w.live (t+3) xs[0] := w.earlier (by omega) src
  refine ⟨dst, ?_⟩
  by_cases near : d ≤ h
  · refine Or.inl ⟨w.earlier (by omega) dst, _, sent, early, ?_⟩
    by_cases zero : d = 0
    · subst d; exact Or.inl rfl
    · exact Or.inr (keep.untilSwitch (c.ahead 0 d a b (by omega) (by omega)) 2
        (by omega) (w.earlier (by omega) src) (w.earlier (by omega) dst))
  · obtain ⟨z, hz, alive, first, last⟩ := c.commonRepeater pos budget keep width radius a
      (by omega) src
    exact Or.inr ⟨z, alive, last d b (by omega) range dst, _, sent, early, first, marks z hz⟩

/-- Protected senders and no new links before the switch make the
relay criterion exact. In particular a second-round direct transmission
cannot introduce an additional recipient. -/
theorem repeated {β : Type} (mail : α → β → Prop) (y : α) (p : β)
    (protectedSrc : ∀ x, mail x p → w.live (t+4) x)
    (noNew : ∀ x, E (t+3) x y → E (t+2) x y) :
    repeatMail w E (t+3) (repeatMail w E (t+2) mail) y p ↔
      ∃ x, mail x p ∧ Notice w E t x y := by
  constructor
  · rintro ⟨hy, z, ⟨_, x, hx, _, first⟩, hz, last⟩
    refine ⟨x, hx, protectedSrc x hx, hy, ?_⟩
    rcases first with eq | edge
    · subst z
      exact last.imp_right (fun e => Or.inl (noNew x e))
    · rcases last with eq | e
      · subst z; exact Or.inr (Or.inl edge)
      · exact Or.inr (Or.inr ⟨z, hz, edge, e⟩)
  · rintro ⟨x, hx, live, hy, route⟩
    have early : w.live (t+3) x := w.earlier (by omega) live
    rcases route with eq | edge | ⟨z, hz, first, last⟩
    · subst x
      exact ⟨hy, y, ⟨early, y, hx, early, Or.inl rfl⟩, hy, Or.inl rfl⟩
    · exact ⟨hy, y, ⟨w.earlier (by omega) hy, x, hx, early, Or.inr edge⟩, hy, Or.inl rfl⟩
    · exact ⟨hy, z, ⟨w.earlier (by omega) hz, x, hx, early, Or.inr first⟩, hz, Or.inr last⟩

/-- Ordinary transition with neither calls nor closures. -/
def Quiet (w : Mesh.World α) (E : Nat → α → α → Prop) (t : Nat) : Prop :=
  ∀ i < 4, ∀ x y, E (t+i+1) x y ↔ E (t+i) x y ∧ w.live (t+i+1) x ∧ w.live (t+i+1) y

theorem Quiet.hold (q : Quiet w E t) : Hold w E t :=
  fun i hi x y e a b => (q i hi x y).mpr ⟨e, a, b⟩

/-- One direction of the temporary exchange. The receiver tags the
remote segments with its own cut ID. The sender's plans exclude self. -/
def exchange (w : Mesh.World α) (t H : Nat) (localCut remote : α)
    (f b : List α) (x : α) (p : α × List α × List α) : Prop :=
  x = localCut ∧ w.live (t+2) localCut ∧ w.live (t+2) remote ∧
    p = (localCut, (f ++ [remote]).take H, (remote :: b).take H)

/-- A reader in range receives exactly the two truncated segments from
this exchange, including the remote introducer even on a singleton side. -/
theorem received {W k : Nat} (c : CycleRows w E t H h row xs)
    (pos : 0 < W) (budget : w.Budget E W k) (q : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (d : Nat) (a : 0 < xs.length) (b : d < xs.length) (range : d ≤ H)
    (src : w.live (t+5) xs[d]) (dst : w.live (t+4) xs[0])
    (r : α) (other : w.live (t+5) r) (peers f back : List α)
    (hf : f = peers.take H) (hb : back = peers.reverse.take H)
    (p : α × List α × List α) :
    repeatMail w E (t+3) (repeatMail w E (t+2)
      (exchange w t H xs[d] r f back)) xs[0] p ↔
      p = (xs[d], (peers ++ [r]).take H, (r :: peers.reverse).take H) := by
  have live : w.live (t+4) xs[d] := w.earlier (by omega) src
  have route := c.notice pos budget q.hold width radius d a b range live dst
  have forward := front [r] peers H H H (by omega) (by omega)
  have reverse := front peers.reverse [r] H H H (by omega) (by omega)
  have single : [r].take H = [r] := List.take_of_length_le (by simp; omega)
  simp only [single, List.cons_append, List.nil_append] at forward reverse
  rw [repeated _ _ _ (fun x hx => hx.1.symm ▸ live)
    (fun x e => ((q 2 (by omega) x _).mp e).1)]
  simp only [exchange, hf, hb, forward, reverse]
  constructor
  · rintro ⟨_, ⟨_, _, _, eq⟩, _⟩; exact eq
  · exact fun eq => ⟨_, ⟨rfl, w.earlier (by omega) src, w.earlier (by omega) other, eq⟩, route⟩

/-- The two broadcasts can run concurrently. Even an out-of-range
reader cannot see the other side's locally tagged notice. -/
theorem isolated {β : Type} (q : Quiet w E t)
    (closed : ∀ y ∈ xs, ∀ x, E t x y → x ∈ xs)
    (mail extra : α → β → Prop) (outside : ∀ x ∈ xs, ∀ p, ¬ extra x p)
    (y : α) (hy : y ∈ xs) (p : β) :
    repeatMail w E (t+3) (repeatMail w E (t+2)
      (fun x v => mail x v ∨ extra x v)) y p ↔
    repeatMail w E (t+3) (repeatMail w E (t+2) mail) y p := by
  have step : ∀ i < 4, ∀ z ∈ xs, ∀ x, x = z ∨ E (t+i) x z → x ∈ xs := by
    intro i hi z hz x hop
    rcases hop with rfl | edge
    · exact hz
    apply closed z hz x
    induction i with
    | zero => exact edge
    | succ i ih => exact ih (by omega) ((q i (by omega) x z).mp edge).1
  constructor
  · rintro ⟨a, z, ⟨b, x, hx, c, u⟩, d, v⟩
    have hz := step 3 (by decide) y hy z v
    exact ⟨a, z, ⟨b, x, hx.resolve_right (outside x (step 2 (by decide) z hz x u) p), c, u⟩, d, v⟩
  · rintro ⟨a, z, ⟨b, x, hx, c, u⟩, d, v⟩
    exact ⟨a, z, ⟨b, x, Or.inl hx, c, u⟩, d, v⟩

theorem bothReceived {W k : Nat} (c : CycleRows w E t H h row xs)
    (pos : 0 < W) (budget : w.Budget E W k) (q : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (d : Nat) (a : 0 < xs.length) (b : d < xs.length) (range : d ≤ H)
    (src : w.live (t+5) xs[d]) (dst : w.live (t+4) xs[0])
    (r : α) (other : w.live (t+5) r) (peers f back : List α)
    (hf : f = peers.take H) (hb : back = peers.reverse.take H)
    (closed : ∀ y ∈ xs, ∀ x, E t x y → x ∈ xs) (apart : r ∉ xs)
    (lf lb : List α) (p : α × List α × List α) :
    repeatMail w E (t+3) (repeatMail w E (t+2) (fun x v =>
      exchange w t H xs[d] r f back x v ∨ exchange w t H r xs[d] lf lb x v)) xs[0] p ↔
      p = (xs[d], (peers ++ [r]).take H, (r :: peers.reverse).take H) := by
  exact (isolated q closed (exchange w t H xs[d] r f back) (exchange w t H r xs[d] lf lb)
    (fun _ hx _ e => apart (e.1 ▸ hx)) _ (List.getElem_mem a) p).trans
    (c.received pos budget q width radius d a b range src dst r other peers f back hf hb p)

private theorem atSplit (pre post : List α) (y : α)
    (c : CycleRows w E t H h row (pre ++ y :: post)) :
    Covers H h (row y) (post ++ pre) := by
  have a := c.cover pre.length (by simp)
  rw [List.getElem_append_right (Nat.le_refl _),
    ← List.drop_drop, List.drop_left, List.take_left] at a
  simp only [Nat.sub_self] at a
  exact a

/-- Derive the reply width from the configured horizon, not observed losses. -/
def replyWidth (H : Nat) := 11 * ((H-1)/25)

open Classical in
noncomputable def plan [DecidableEq α] (w : Mesh.World α) (E : Nat → α → α → Prop)
    (t H : Nat) (row : α → List α) (x : α) : List α :=
  let mail := fun y => if E t x y ∧ w.live (t+1) y then some ((row y).take (replyWidth H)) else none
  ((scan x mail (row x)).getD (row x)).take H

theorem planned [DecidableEq α] {W k : Nat} {x : α}
    (c : CycleRows w E t H h row (x :: xs))
    (pos : 0 < W) (budget : w.Budget E W k)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k) (reader : w.live (t+1) x) :
    plan w E t H row x = xs.take H := by
  have first := c.cover 0 (by simp)
  simp at first
  refine renewCapped (replyWidth H) (by unfold replyWidth; omega) pos budget width radius
    x xs c.unique row first ?_ reader ?_
  · intro pre y post eq
    subst xs
    exact atSplit (x :: pre) post y c
  · intro y hy
    obtain ⟨_, _, _, eq⟩ := first
    rw [eq] at hy
    exact ⟨c.live y (List.mem_cons_of_mem _ (List.mem_of_mem_take hy)),
      c.linked x (by simp) y (eq.symm ▸ hy)⟩

/-- At the switch, filtering both plans by the new links accounts for
every incident link, including incoming calls to previously unlinked IDs.
Agreement must cover those callers too, not just the local targets. -/
theorem exactRows (f b : List α) (old live left right : α → Bool)
    (targets : ∀ y, left y = true ↔ y ∈ f ∨ y ∈ b)
    (agree : ∀ y, live y = true → right y = left y) (y : α) :
    let linked := fun z => switchLink (old z) (live z) (left z) (right z)
    linked y = true ↔ y ∈ f.filter linked ∨ y ∈ b.filter linked := by
  intro linked
  simp only [List.mem_filter]
  constructor
  · intro edge
    have chosen : left y = true := by
      unfold linked switchLink at edge
      cases l : live y with
      | false => simp [l] at edge
      | true =>
        rw [agree y l] at edge
        cases o : old y <;> cases a : left y <;> simp_all
    exact ((targets y).mp chosen).imp (fun h => ⟨h, edge⟩) (fun h => ⟨h, edge⟩)
  · exact fun h => h.elim And.right And.right

private theorem inside (c : CycleRows w E t H h row xs) {x y : α}
    (hx : x ∈ xs) (hy : y ∈ row x) : y ∈ xs := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨_, _, _, eq⟩ := c.cover i hi
  rw [eq] at hy
  exact (List.mem_append.mp (List.mem_of_mem_take hy)).elim
    List.mem_of_mem_drop List.mem_of_mem_take

theorem closed (c : CycleRows w E t H h row xs) {rev : α → List α}
    (other : CycleRows w E t H h rev xs.reverse)
    (exactLinks : ∀ y ∈ xs, ∀ x, E t y x ↔ x ∈ row y ∨ x ∈ rev y)
    (y : α) (hy : y ∈ xs) (x : α) (edge : E t x y) : x ∈ xs := by
  rcases (exactLinks y hy x).mp (c.symm _ _ edge) with f | b
  · exact c.inside hy f
  · exact List.mem_reverse.mp (other.inside (List.mem_reverse.mpr hy) b)

/-- The remote device uses only replies to its own first-round exchange.
The two orientations need not store prefixes of equal length. -/
theorem fromRows [DecidableEq α] {W k : Nat} (c : CycleRows w E t H h row xs)
    (pos : 0 < W) (budget : w.Budget E W k) (q : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (d : Nat) (a : 0 < xs.length) (b : d < xs.length) (range : d ≤ H)
    (src : w.live (t+5) xs[d]) (dst : w.live (t+4) xs[0])
    (r : α) (other : w.live (t+5) r) (peers : List α) (f back : α → List α)
    (cf : CycleRows w E t H h f (r :: peers))
    (cb : CycleRows w E t H h back (r :: peers.reverse))
    {rev : α → List α} (opposite : CycleRows w E t H h rev xs.reverse)
    (exactLinks : ∀ y ∈ xs, ∀ x, E t y x ↔ x ∈ row y ∨ x ∈ rev y) (apart : r ∉ xs)
    (lf lb : List α) (p : α × List α × List α) :
    repeatMail w E (t+3) (repeatMail w E (t+2) (fun x v =>
      exchange w t H xs[d] r (plan w E t H f r) (plan w E t H back r) x v ∨
      exchange w t H r xs[d] lf lb x v)) xs[0] p ↔
      p = (xs[d], (peers ++ [r]).take H, (r :: peers.reverse).take H) := by
  have live : w.live (t+1) r := w.earlier (by omega) other
  exact c.bothReceived pos budget q width radius d a b range src dst r other peers _ _
    (cf.planned pos budget width radius live) (cb.planned pos budget width radius live)
    (c.closed opposite exactLinks) apart lf lb p

end CycleRows

/-- A non-introducer scans only its frozen plan. Insert before the pivot in
reverse order and after it in forward order. Silence leaves the plan intact. -/
def applyNotice [DecidableEq α] (before : Bool) (pivot : α) (remote : List α) :
    Nat → List α → List α
  | 0, _ | _, [] => []
  | n+1, x::xs =>
    if x = pivot then
      if before then (remote ++ x::xs).take (n+1) else x :: (remote ++ xs).take n
    else x :: applyNotice before pivot remote n xs

/-- Beyond the horizon even a delivered packet is harmless. Within range
only the actual segment prefix is needed, not the position of the cut. -/
theorem readerView [DecidableEq α] (before : Bool) (pivot : α)
    (pre post remote : List α) (H : Nat) (packet : Option (List α))
    (unique : pivot ∉ pre) :
    ∀ b, H ≤ b → (pre.length < H → packet = some (remote.take b)) →
      (match packet with
       | none => (pre ++ pivot::post).take H
       | some ids => applyNotice before pivot ids H ((pre ++ pivot::post).take H)) =
      (pre ++ (if before then remote ++ pivot::post else pivot :: (remote ++ post))).take H := by
  induction pre generalizing H with
  | nil =>
    intro b hb got
    cases H with
    | zero => cases packet <;> simp [applyNotice]
    | succ n =>
      rw [got (by simp)]
      cases before
      · simp only [List.nil_append, List.take_succ_cons, applyNotice, ite_true, Bool.false_eq_true,
          ite_false, List.cons.injEq, true_and]
        exact front post remote n b n (by omega) (by omega)
      · simpa [applyNotice] using front (pivot::post) remote (n+1) b (n+1) hb (by omega)
  | cons x pre ih =>
    intro b hb got
    cases H with
    | zero => cases packet <;> simp [applyNotice]
    | succ n =>
      simp only [List.mem_cons, not_or] at unique
      have step := ih n unique.2 b (by omega) (fun h => got (by simpa using h))
      cases packet <;> simp [applyNotice, Ne.symm unique.1] at step ⊢ <;> exact step

/-- Each segment sees the other between its end and its beginning. -/
def SegmentPlans (H : Nat) (us vs : List α) (alive : α → Bool) (f b : α → List α) : Prop :=
  ∀ p x q, us = p ++ x :: q → alive x = true →
    f x = (q ++ vs ++ p).take H ∧ b x = (p.reverse ++ vs.reverse ++ q.reverse).take H

theorem joinPlans {H : Nat} {u v : List α} {alive : α → Bool} {f b : α → List α}
    (left : SegmentPlans H u v alive f b) (right : SegmentPlans H v u alive f b) :
    Plans H (u ++ v) alive f b := by
  intro p x q eq ax
  rcases List.append_eq_append_iff.mp eq with ⟨r, rfl, hv⟩ | ⟨r, rfl, hq⟩
  · simpa using right r x q hv ax
  · cases r with
    | nil => simpa using right [] x q (by simpa using hq.symm) ax
    | cons y r =>
      simp only [List.cons_append, List.cons.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      simpa using left p x r rfl ax

/-- The introducer cannot look for itself in its own row. -/
def updateRow [DecidableEq α] (H : Nat) (back : Bool) (x pivot : α)
    (old : List α) (packet : Option (List α)) : List α :=
  match packet with
  | none => old
  | some ids => if x = pivot then
      (if back then old ++ ids else ids ++ old).take H
    else applyNotice back pivot ids H old

theorem segmentUpdate [DecidableEq α] {H : Nat} {alive : α → Bool}
    {f b : α → List α} {u : List α} {z : α} (remote : List α)
    (old : Plans H (u ++ [z]) alive f b) (unique : z ∉ u)
    (pf pb : α → Option (List α))
    (source : pf z = some (remote.take H) ∧ pb z = some (remote.reverse.take H))
    (received : ∀ p x q, u = p ++ x :: q → alive x = true →
      (q.length < H → pf x = some (remote.take H)) ∧
      (p.length < H → pb x = some (remote.reverse.take H))) :
    SegmentPlans H (u ++ [z]) remote alive
      (fun x => updateRow H false x z (f x) (pf x))
      (fun x => updateRow H true x z (b x) (pb x)) := by
  intro p x q eq ax
  obtain ⟨hf, hb⟩ := old p x q eq ax
  by_cases empty : q = []
  · subst q
    have l := congrArg List.length eq
    simp at l
    have e := List.append_inj_right eq l
    simp at e
    subst x
    simpa [updateRow, source.1, source.2, hf, hb] using
      And.intro (front p remote H H H (Nat.le_refl H) (Nat.le_refl H))
        (front remote.reverse p.reverse H H H (Nat.le_refl H) (Nat.le_refl H))
  rcases List.append_eq_append_iff.mp eq with ⟨r, rfl, h⟩ | ⟨r, rfl, h⟩
  · have len := congrArg List.length h
    simp at len
    exact False.elim (empty (List.eq_nil_of_length_eq_zero (by omega)))
  · cases r with
    | nil => simp at h; exact False.elim (empty h.2)
    | cons y r =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp at unique
      obtain ⟨a, d⟩ := received p x r rfl ax
      have fw := readerView false z r p remote H (pf x) unique.2.2 H (Nat.le_refl H) a
      have bw := readerView true z p.reverse r.reverse remote.reverse H (pb x)
        (by simpa using unique.1) H (Nat.le_refl H) (by simpa using d)
      cases ef : pf x <;> cases eb : pb x <;>
        simp [updateRow, hf, hb, ef, eb, Ne.symm unique.2.1] at fw bw ⊢ <;>
        exact ⟨fw, bw⟩

abbrev Packet (α : Type) := α × List α × List α

/-- Use one copy for both directions. No cut ID is needed on silence. -/
def readMail [DecidableEq α] (H : Nat) (back : Bool) (x : α) (old : List α)
    (mail : List (Packet α)) : List α :=
  match mail with
  | [] => old
  | (z, f, b) :: _ => updateRow H back x z old (some (if back then b else f))

private theorem firstCopy {mail : List (Packet α)} {p : Packet α}
    (copies : ∀ v, v ∈ mail ↔ v = p) : mail.head? = some p := by
  cases mail with
  | nil => exact False.elim (List.not_mem_nil ((copies p).mpr rfl))
  | cons a l => simp [(copies a).mp (by simp)]

/-- Even where delivery is optional, the tag must be local: a wrong
pivot could trigger insertion inside an otherwise unaffected row. -/
theorem segmentMail [DecidableEq α] {H : Nat} {alive : α → Bool}
    {f b : α → List α} {u : List α} {z : α} (remote : List α)
    (old : Plans H (u ++ [z]) alive f b) (unique : z ∉ u)
    (mail : α → List (Packet α))
    (tags : ∀ x ∈ u ++ [z], alive x = true → ∀ v ∈ mail x, v.1 = z)
    (source : ∀ v, v ∈ mail z ↔ v = (z, remote.take H, remote.reverse.take H))
    (near : ∀ p x q, u = p ++ x :: q → alive x = true →
      q.length < H ∨ p.length < H →
      ∀ v, v ∈ mail x ↔ v = (z, remote.take H, remote.reverse.take H)) :
    SegmentPlans H (u ++ [z]) remote alive
      (fun x => readMail H false x (f x) (mail x))
      (fun x => readMail H true x (b x) (mail x)) := by
  let pf := fun x => (mail x).head?.map (fun v => v.2.1)
  let pb := fun x => (mail x).head?.map (fun v => v.2.2)
  have rows := segmentUpdate remote old unique pf pb
    (by simp [pf, pb, firstCopy source]) (by
      intro p x q eq ax
      constructor
      · intro h; simp [pf, firstCopy (near p x q eq ax (.inl h))]
      · intro h; simp [pb, firstCopy (near p x q eq ax (.inr h))])
  intro p x q eq ax
  have result := rows p x q eq ax
  have tag := tags x (by rw [eq]; simp) ax
  cases e : mail x with
  | nil => simpa [pf, pb, e, updateRow, readMail] using result
  | cons v l =>
    have hz := tag v (by rw [e]; simp)
    rcases v with ⟨a, s, d⟩
    change a = z at hz
    subst a
    simpa [pf, pb, e, readMail] using result

namespace CycleRows

/-- No distance restriction: isolation fixes the tag even for extra copies. -/
theorem localTag {w : Mesh.World α} {E : Nat → α → α → Prop} {t H h : Nat}
    {row rev : α → List α} {xs : List α} (c : CycleRows w E t H h row xs)
    (opposite : CycleRows w E t H h rev xs.reverse)
    (exactLinks : ∀ y ∈ xs, ∀ x, E t y x ↔ x ∈ row y ∨ x ∈ rev y)
    (q : Quiet w E t) {z r y : α} (apart : r ∉ xs) (hy : y ∈ xs)
    {f b lf lb : List α} {p : Packet α}
    (got : repeatMail w E (t+3) (repeatMail w E (t+2) (fun x v =>
      exchange w t H z r f b x v ∨ exchange w t H r z lf lb x v)) y p) :
    p.1 = z := by
  have only := (isolated q (c.closed opposite exactLinks) (exchange w t H z r f b)
    (exchange w t H r z lf lb) (fun x hx _ e => apart (e.1 ▸ hx)) y hy p).mp got
  obtain ⟨_, _, ⟨_, _, ⟨_, _, _, rfl⟩, _⟩, _⟩ := only
  rfl

variable {w : Mesh.World α} {E : Nat → α → α → Prop} {t H h : Nat}
  {row rev : α → List α} {xs : List α}

/-- Moving the boundary of the proof cycle changes neither stored lists nor links. -/
theorem recut (a b : List α) (c : CycleRows w E t H h row (a ++ b)) :
    CycleRows w E t H h row (b ++ a) := by
  have same : ∀ x, x ∈ b ++ a → x ∈ a ++ b := by simp [or_comm]
  refine ⟨List.perm_append_comm.nodup c.unique, fun x hx => c.live x (same x hx), ?_,
    fun x hx => c.linked x (same x hx), c.symm⟩
  intro i hi
  by_cases lt : i < b.length
  · rw [List.getElem_append_left lt, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), List.append_assoc]
    apply atSplit (a ++ b.take i) (b.drop (i+1)) b[i]
    rwa [List.append_assoc, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
  · rw [List.getElem_append_right (by omega), List.take_append, List.drop_append,
      List.drop_eq_nil_of_le (show b.length ≤ i+1 by omega), List.nil_append,
      List.take_of_length_le (by omega), show i+1-b.length = i-b.length+1 by omega,
      ← List.append_assoc]
    have j : i-b.length < a.length := by simp at hi; omega
    apply atSplit (a.take (i-b.length)) (a.drop (i-b.length+1) ++ b) a[i-b.length]
    rw [← List.cons_append, ← List.append_assoc, ← List.drop_eq_getElem_cons j,
      List.take_append_drop]
    exact c

/-- All surviving readers reconstruct both frozen directions independently. -/
theorem frozenPlans [DecidableEq α] {W k : Nat} (c : CycleRows w E t H h row xs)
    (opposite : CycleRows w E t H h rev xs.reverse)
    (pos : 0 < W) (budget : w.Budget E W k) (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    {alive : α → Bool} (still : ∀ x, alive x = true → w.live (t+1) x) :
    Plans H xs alive (plan w E t H row) (plan w E t H rev) := by
  intro a x b eq ax
  subst xs
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append] at opposite
  exact ⟨(recut a (x :: b) c).planned pos budget width radius (still x ax),
    (recut b.reverse (x :: a.reverse) opposite).planned pos budget width radius (still x ax)⟩

/-- Flags use the source's stored lists, not the surviving recipients. -/
def selected (k : Nat) (row rev : α → List α) (x z : α) : Prop :=
  z ∈ repeaters k (row x) ∨ z ∈ repeaters k (rev x)

/-- A filtered inbox need not match a full broadcast outside the horizon.
It suffices that it contains the marked deliveries and no foreign contents. -/
theorem selectiveSegment [DecidableEq α] {W k : Nat} {u : List α} {z : α}
    (c : CycleRows w E t H h row (u ++ [z]))
    (opposite : CycleRows w E t H h rev (u ++ [z]).reverse)
    (pos : 0 < W) (budget : w.Budget E W k) (keep : Hold w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k) (src : w.live (t+4) z)
    {alive : α → Bool} (still : ∀ x, alive x = true → w.live (t+4) x)
    (remote : List α) (initial : α → Packet α → Prop) (mail : α → List (Packet α))
    (sent : initial z (z, remote.take H, remote.reverse.take H))
    (lower : ∀ x v, flagged w E t (selected k row rev) initial x v → v ∈ mail x)
    (upper : ∀ x ∈ u ++ [z], ∀ v ∈ mail x, v = (z, remote.take H, remote.reverse.take H)) :
    SegmentPlans H (u ++ [z]) remote alive
      (fun x => readMail H false x (plan w E t H row x) (mail x))
      (fun x => readMail H true x (plan w E t H rev x) (mail x)) := by
  refine segmentMail remote (c.frozenPlans opposite pos budget width radius
    (fun x hx => w.earlier (by omega) (still x hx))) ?_ mail ?_ ?_ ?_
  · intro hz
    exact (List.nodup_append.mp c.unique).2.2 z hz z (by simp) rfl
  · intro x hx _ v hv; rw [upper x hx v hv]
  · intro v
    refine ⟨upper z (by simp) v, ?_⟩
    rintro rfl
    have early : w.live (t+3) z := w.earlier (by omega) src
    exact lower _ _ ⟨src, Or.inl ⟨early, z, sent, early, Or.inl rfl⟩⟩
  · intro p x q eq ax near v
    subst u
    refine ⟨upper x (by simp) v, ?_⟩
    rintro rfl
    apply lower
    have reach {g : α → List α} (a b : List α)
        (rows : CycleRows w E t H h g (z :: (a ++ x :: b)))
        (marks : ∀ y ∈ repeaters k (g z), selected k row rev z y) (small : a.length < H) :
        flagged w E t (selected k row rev) initial x (z, remote.take H, remote.reverse.take H) := by
      have idx : a.length+1 < (z :: (a ++ x :: b)).length := by simp
      have tag : (z :: (a ++ x :: b))[a.length+1] = x := by simp
      have dst := still x ax
      have live : w.live (t+4) (z :: (a ++ x :: b))[a.length+1] := tag.symm ▸ dst
      have got := rows.flaggedReach pos budget keep width radius (by simp) src _ marks
        initial _ sent _ idx small live
      rwa [tag] at got
    rcases near with right | left
    · apply reach (g := rev) q.reverse p.reverse _ (fun _ m => Or.inr m) (by simpa)
      simpa using opposite
    · exact reach p q (recut _ [z] c) (fun _ m => Or.inl m) left

/-- Both sides use one inbox. Only the marked repeats are needed, even when
    the two introducers exchange unequal prefixes and both notices circulate. -/
theorem selectiveMerged [DecidableEq α] {W k : Nat} {u v : List α} {z r : α}
    (a : CycleRows w E t H h row (u ++ [z]))
    (ar : CycleRows w E t H h rev (u ++ [z]).reverse)
    (b : CycleRows w E t H h row (v ++ [r]))
    (br : CycleRows w E t H h rev (v ++ [r]).reverse)
    (links : ∀ y ∈ (u ++ [z]) ++ (v ++ [r]), ∀ x, E t y x ↔ x ∈ row y ∨ x ∈ rev y)
    (unique : ((u ++ [z]) ++ (v ++ [r])).Nodup)
    (pos : 0 < W) (budget : w.Budget E W k) (quiet : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (src : w.live (t+5) z) (other : w.live (t+5) r)
    {alive : α → Bool} (still : ∀ x, alive x = true → w.live (t+4) x)
    (mail : α → List (Packet α))
    (received : ∀ y p, p ∈ mail y ↔ flagged w E t (selected k row rev) (fun x q =>
      exchange w t H z r (plan w E t H row r) (plan w E t H rev r) x q ∨
      exchange w t H r z (plan w E t H row z) (plan w E t H rev z) x q) y p) :
    Plans H ((u ++ [z]) ++ (v ++ [r])) alive
      (fun x => readMail H false x (plan w E t H row x) (mail x))
      (fun x => readMail H true x (plan w E t H rev x) (mail x)) := by
  let send := fun x y => exchange w t H x y (plan w E t H row y) (plan w E t H rev y)
  have side {s peers : List α} {x y : α}
      (c : CycleRows w E t H h row (s ++ [x]))
      (d : CycleRows w E t H h rev (s ++ [x]).reverse)
      (f : CycleRows w E t H h row (peers ++ [y]))
      (g : CycleRows w E t H h rev (peers ++ [y]).reverse)
      (edges : ∀ j ∈ s ++ [x], ∀ i, E t j i ↔ i ∈ row j ∨ i ∈ rev j)
      (apart : y ∉ s ++ [x]) (lx : w.live (t+5) x) (ly : w.live (t+5) y)
      (got : ∀ j p, p ∈ mail j ↔ flagged w E t (selected k row rev)
        (fun i q => send x y i q ∨ send y x i q) j p) :
      SegmentPlans H (s ++ [x]) (peers ++ [y]) alive
        (fun j => readMail H false j (plan w E t H row j) (mail j))
        (fun j => readMail H true j (plan w E t H rev j) (mail j)) := by
    have live : w.live (t+1) y := w.earlier (by omega) ly
    have cf : CycleRows w E t H h row (y :: peers) := recut peers [y] f
    have cb : CycleRows w E t H h rev (y :: peers.reverse) := by simpa using g
    have fw := front [y] peers H H H (by omega) (by omega)
    have bw := front peers.reverse [y] H H H (by omega) (by omega)
    have single : [y].take H = [y] := List.take_of_length_le (by simp; omega)
    simp only [single, List.cons_append, List.nil_append] at fw bw
    have payload : ((plan w E t H row y ++ [y]).take H, (y :: plan w E t H rev y).take H) =
        ((peers ++ [y]).take H, (peers ++ [y]).reverse.take H) := by
      rw [cf.planned pos budget width radius live, cb.planned pos budget width radius live]
      simp only [fw, bw, List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
    refine selectiveSegment c d pos budget quiet.hold width radius (w.earlier (by omega) lx)
      still _ (fun i q => send x y i q ∨ send y x i q) mail ?_ (fun j p => (got j p).mpr) ?_
    · exact Or.inl ⟨rfl, w.earlier (by omega) lx, w.earlier (by omega) ly,
        congrArg (Prod.mk x) payload.symm⟩
    · intro j hj p hp
      have full := flaggedSubset ((got j p).mp hp)
      have only := (isolated quiet (c.closed d edges) (send x y) (send y x)
        (fun i hi _ e => apart (e.1 ▸ hi)) j hj p).mp full
      obtain ⟨_, _, ⟨_, _, ⟨_, _, _, eq⟩, _⟩, _⟩ := only
      exact eq.trans (congrArg (Prod.mk x) payload)
  have sep := (List.nodup_append.mp unique).2.2
  apply joinPlans
  · exact side a ar b br (fun j hj => links j (List.mem_append_left _ hj))
      (fun hr => sep r hr r (by simp) rfl) src other received
  · refine side b br a ar (fun j hj => links j (List.mem_append_right _ hj))
      (fun hz => sep z (by simp) z hz rfl) other src ?_
    intro j p
    rw [received]
    conv => lhs; arg 5; ext i q; rw [or_comm]

/-- The reader can be near the cut in either direction. Only the proof rotates
    the cycle; both cases use the same local inbox and the same remote rows. -/
theorem receivedSegment [DecidableEq α] {W k : Nat} {u : List α} {z r : α}
    (c : CycleRows w E t H h row (u ++ [z]))
    (opposite : CycleRows w E t H h rev (u ++ [z]).reverse)
    (links : ∀ y ∈ u ++ [z], ∀ x, E t y x ↔ x ∈ row y ∨ x ∈ rev y)
    (pos : 0 < W) (budget : w.Budget E W k) (quiet : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (src : w.live (t+5) z) (other : w.live (t+5) r) (apart : r ∉ u ++ [z])
    {peers : List α} {f back : α → List α}
    (cf : CycleRows w E t H h f (r :: peers))
    (cb : CycleRows w E t H h back (r :: peers.reverse))
    {alive : α → Bool} (still : ∀ x, alive x = true → w.live (t+4) x)
    (lf lb : List α) (mail : α → List (Packet α))
    (received : ∀ y v, v ∈ mail y ↔
      repeatMail w E (t+3) (repeatMail w E (t+2) (fun x p =>
        exchange w t H z r (plan w E t H f r) (plan w E t H back r) x p ∨
        exchange w t H r z lf lb x p)) y v) :
    SegmentPlans H (u ++ [z]) (peers ++ [r]) alive
      (fun x => readMail H false x (plan w E t H row x) (mail x))
      (fun x => readMail H true x (plan w E t H rev x) (mail x)) := by
  have atReader {s : List α} {g j : α → List α} (c : CycleRows w E t H h g s)
      (opposite : CycleRows w E t H h j s.reverse)
      (links : ∀ y ∈ s, ∀ x, E t y x ↔ x ∈ g y ∨ x ∈ j y) (apart : r ∉ s)
      (a : List α) (x : α) (b : List α) (d : Nat)
      (cut : s = a ++ x :: b)
      (bound : d < (x :: b ++ a).length) (range : d ≤ H)
      (tag : (x :: b ++ a)[d] = z) (dst : w.live (t+4) x) (v : Packet α) :
      v ∈ mail x ↔ v = (z, (peers ++ [r]).take H, (peers ++ [r]).reverse.take H) := by
    have fw := recut a (x :: b) (cut ▸ c : CycleRows w E t H h g (a ++ x :: b))
    have bw : CycleRows w E t H h j (x :: b ++ a).reverse := by
      rw [cut, List.reverse_append] at opposite
      rw [List.reverse_append]
      exact recut _ _ opposite
    have same : ∀ y, y ∈ x :: b ++ a ↔ y ∈ s := by
      intro y; rw [cut, List.mem_append, List.mem_append, or_comm]
    have result := fw.fromRows pos budget quiet width radius d (by simp) bound range
      (tag.symm ▸ src) dst r other peers f back cf cb bw
      (fun y hy => links y ((same y).mp hy)) (fun hr => apart ((same r).mp hr)) lf lb v
    rw [received]
    rw [tag] at result
    simpa only [List.cons_append, List.getElem_cons_zero, List.reverse_append,
      List.reverse_singleton, List.nil_append] using result
  refine segmentMail _ (c.frozenPlans opposite pos budget width radius
    (fun x hx => w.earlier (by omega) (still x hx))) ?_ mail ?_ ?_ ?_
  · intro hz
    exact (List.nodup_append.mp c.unique).2.2 z hz z (by simp) rfl
  · intro x hx _ v hv
    exact c.localTag opposite links quiet apart hx ((received x v).mp hv)
  · exact atReader c opposite links apart u z [] 0 rfl (by simp) (by omega) rfl (w.earlier (by omega) src)
  · intro p x q eq ax near
    subst u
    rcases near with right | left
    · apply atReader c opposite links apart p x (q ++ [z]) (q.length+1) (by simp) (by simp)
        (by omega) _ (still x ax)
      simp only [List.cons_append, List.getElem_cons_succ, List.append_assoc,
        List.getElem_append_right (Nat.le_refl q.length), Nat.sub_self,
        List.getElem_cons_zero]
    · apply atReader opposite (g := rev) (j := row) (by simpa using c)
        (fun y hy v => (links y (List.mem_reverse.mp hy) v).trans or_comm)
        (fun hr => apart (List.mem_reverse.mp hr)) (z :: q.reverse) x p.reverse
        (p.length+1) (by simp) (by simp) (by omega) _ (still x ax)
      simp only [List.cons_append, List.getElem_cons_succ,
        List.getElem_append_right (show p.reverse.length ≤ p.length by simp),
        List.length_reverse, Nat.sub_self, List.getElem_cons_zero]

/-- One inbox per reader suffices on both sides. The boundary moves only in
    the proof of the sender's view, never in the local state. -/
theorem mergedPlans [DecidableEq α] {W k : Nat} {u v : List α} {z r : α}
    (a : CycleRows w E t H h row (u ++ [z]))
    (ar : CycleRows w E t H h rev (u ++ [z]).reverse)
    (b : CycleRows w E t H h row (v ++ [r]))
    (br : CycleRows w E t H h rev (v ++ [r]).reverse)
    (links : ∀ y ∈ (u ++ [z]) ++ (v ++ [r]), ∀ x, E t y x ↔ x ∈ row y ∨ x ∈ rev y)
    (unique : ((u ++ [z]) ++ (v ++ [r])).Nodup)
    (pos : 0 < W) (budget : w.Budget E W k) (quiet : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (src : w.live (t+5) z) (other : w.live (t+5) r)
    {alive : α → Bool} (still : ∀ x, alive x = true → w.live (t+4) x)
    (mail : α → List (Packet α))
    (received : ∀ y p, p ∈ mail y ↔
      repeatMail w E (t+3) (repeatMail w E (t+2) (fun x q =>
        exchange w t H z r (plan w E t H row r) (plan w E t H rev r) x q ∨
        exchange w t H r z (plan w E t H row z) (plan w E t H rev z) x q)) y p) :
    Plans H ((u ++ [z]) ++ (v ++ [r])) alive
      (fun x => readMail H false x (plan w E t H row x) (mail x))
      (fun x => readMail H true x (plan w E t H rev x) (mail x)) := by
  have front {s : List α} {x : α} (c : CycleRows w E t H h row (s ++ [x])) :
      CycleRows w E t H h row (x :: s) := recut s [x] c
  have sep := (List.nodup_append.mp unique).2.2
  apply joinPlans
  · exact receivedSegment a ar (fun y hy => links y (List.mem_append_left _ hy))
      pos budget quiet width radius src other (fun hr => sep r hr r (by simp) rfl)
      (front b) (by simpa using br) still _ _ mail received
  · refine receivedSegment b br (fun y hy => links y (List.mem_append_right _ hy))
      pos budget quiet width radius other src (fun hz => sep z (by simp) z hz rfl)
      (front a) (by simpa using ar) still (plan w E t H row r) (plan w E t H rev r) mail ?_
    intro y p
    rw [received]
    conv => lhs; arg 4; arg 4; ext x q; rw [or_comm]

end CycleRows

/-- Apply the switch to every surviving sender, including callers from
    independent cycles. Only installed links are used to prune local state. -/
theorem switchRows {H : Nat} {live : α → Bool} {f b : α → List α}
    (cycles : ∀ x, live x = true → ∃ xs : List α,
      x ∈ xs ∧ xs.Nodup ∧ Plans H xs live f b)
    (choose : α → α → Bool) (targets : ∀ x y, choose x y = true ↔ x ≠ y ∧ (y ∈ f x ∨ y ∈ b x))
    (old : α → Bool) {x : α} (ax : live x = true) :
    let linked := fun y => switchLink (old y) (live y) (choose x y) (choose y x)
    (∀ y, linked y = true ↔ y ∈ (f x).filter linked ∨ y ∈ (b x).filter linked) ∧
    (∀ y, y ∈ f x ∨ y ∈ b x → linked y = live y) := by
  intro linked
  have agree := fun y ay => mutualTargets cycles choose targets ax (y := y) ay
  have localTargets : ∀ y, choose x y = true ↔ y ∈ f x ∨ y ∈ b x := by
    intro y
    rw [targets]
    refine ⟨And.right, fun mem => ⟨?_, mem⟩⟩
    intro eq
    subst y
    obtain ⟨xs, hx, nd, plans⟩ := cycles x ax
    obtain ⟨p, q, split⟩ := List.append_of_mem hx
    obtain ⟨hf, hb⟩ := plans p x q split ax
    rw [split] at nd
    have absent := (List.nodup_cons.mp (show (x :: (q ++ p)).Nodup from
      List.perm_append_comm.nodup nd)).1
    rw [hf, hb] at mem
    rcases mem with a | a
    · exact absent (List.mem_of_mem_take a)
    · exact absent (List.mem_reverse.mp (by rw [List.reverse_append]; exact List.mem_of_mem_take a))
  refine ⟨CycleRows.exactRows _ _ old live _ _ localTargets agree, ?_⟩
  intro y hy
  unfold linked switchLink
  cases l : live y with
  | false => simp
  | true => rw [agree y l, (localTargets y).mpr hy]; cases old y <;> rfl

namespace CycleRows
open Classical
variable {w : Mesh.World α} {E : Nat → α → α → Prop} {t H h W k : Nat}
  {row f : α → List α} {u v : List α}

/-- One direction of the next epoch. The link test is needed only on
    planned targets; the survivor filter on the full cycle is a proof witness. -/
theorem mergedRows (a : CycleRows w E t H h row u) (b : CycleRows w E t H h row v)
    (ua : ∀ x ∈ v, w.live (t+5) x → ∃ z, Piece w E t h z u)
    (vb : ∀ x ∈ u, w.live (t+5) x → ∃ z, Piece w E t h z v)
    (unique : (u ++ v).Nodup) (pos : 0 < W) (budget : w.Budget E W k)
    (keep : Hold w E t) (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (plans : ∀ l x r, u ++ v = l ++ x :: r → w.live (t+5) x → f x = (r ++ l).take H)
    (linked : α → α → Bool) (actual : ∀ x y, linked x y = true ↔ E (t+5) x y)
    (symm : ∀ x y, E (t+5) x y → E (t+5) y x)
    (installed : ∀ x, w.live (t+5) x → ∀ y ∈ f x, linked x y = decide (w.live (t+5) y)) :
    CycleRows w E (t+5) H h (fun x => (f x).filter (linked x))
      ((u ++ v).filter fun y => decide (w.live (t+5) y)) := by
  let p := fun y => decide (w.live (t+5) y)
  refine ⟨unique.filter _, fun _ hy => of_decide_eq_true (List.mem_filter.mp hy).2, ?_,
    fun x _ y hy => (actual x y).mp (List.mem_filter.mp hy).2, symm⟩
  intro i hi
  let xs := (u ++ v).filter p
  let x := xs[i]
  have split : (u ++ v).filter p = xs.take i ++ x :: xs.drop (i+1) := by
    unfold x; rw [← List.drop_eq_getElem_cons (show i < xs.length from hi), List.take_append_drop]
  obtain ⟨j, tail, e, hj, ht⟩ := List.filter_eq_append_iff.mp split
  obtain ⟨gap, r, et, silent, alive, hr⟩ := List.filter_eq_cons_iff.mp ht
  have ax : w.live (t+5) x := of_decide_eq_true alive
  let l := j ++ gap
  have cut : u ++ v = l ++ x :: r := by rw [e, et]; simp [l]
  have hl : l.filter p = xs.take i := by
    rw [List.filter_append, List.filter_eq_nil_iff.mpr silent, List.append_nil, hj]
  have step (s d away : List α) (c : CycleRows w E t H h row (d ++ x :: s))
      (other : ∃ z, Piece w E t h z away) (order : r ++ l = s ++ away ++ d) :
      Covers H h ((f x).filter (linked x)) ((r ++ l).filter p) := by
    obtain ⟨z, remote⟩ := other
    have localRows : CycleRows w E t H h row ((s ++ d) ++ [x]) := by
      rw [List.append_assoc]; exact recut (d ++ [x]) s (by simpa using c)
    have eq := plans l x r cut ax
    rw [order, ← exactView s d away H H (by omega)] at eq
    rw [eq, order]
    exact insertedReserve pos budget keep width radius x z s away d _ (localRows.home ax) remote
      (by rw [← eq]; exact installed x ax)
  change Covers H h ((f x).filter (linked x)) (xs.drop (i+1) ++ xs.take i)
  rw [← hr, ← hl, ← List.filter_append]
  rcases List.append_eq_append_iff.mp cut with ⟨d, el, ev⟩ | ⟨s, eu, er⟩
  · exact step r d u (ev ▸ b) (ua x (by rw [ev]; simp) ax) (by simp [el])
  · cases s with
    | nil => simp at er eu; exact step r [] u (by simp; rwa [er]) (ua x (by rw [← er]; simp) ax) (by simp [eu])
    | cons y s =>
      simp only [List.cons_append, List.cons.injEq] at er
      exact step s l v (by rw [← er.1] at eu; rwa [← eu])
        (vb x (by rw [eu, ← er.1]; simp) ax) (by simp [er.2])

/-- The two installed directions describe the same survivor cycle. Other
networks need only justify their own decisions, not share their rows. -/
theorem mergedBand {rev b : α → List α} {z r : α}
    (a : CycleRows w E t H h row (u ++ [z]))
    (ar : CycleRows w E t H h rev (u ++ [z]).reverse)
    (c : CycleRows w E t H h row (v ++ [r]))
    (cr : CycleRows w E t H h rev (v ++ [r]).reverse)
    (src : w.live (t+5) z) (other : w.live (t+5) r)
    (unique : ((u ++ [z]) ++ (v ++ [r])).Nodup)
    (pos : 0 < W) (budget : w.Budget E W k) (keep : Hold w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (plans : Plans H ((u ++ [z]) ++ (v ++ [r])) (fun x => decide (w.live (t+5) x)) f b)
    (outside : ∀ x, w.live (t+5) x → x ∉ (u ++ [z]) ++ (v ++ [r]) →
      ∃ xs, x ∈ xs ∧ xs.Nodup ∧ Plans H xs (fun y => decide (w.live (t+5) y)) f b)
    (choose : α → α → Bool) (targets : ∀ x y, choose x y = true ↔ x ≠ y ∧ (y ∈ f x ∨ y ∈ b x))
    (linked : α → α → Bool) (actual : ∀ x y, linked x y = true ↔ E (t+5) x y)
    (symm : ∀ x y, E (t+5) x y → E (t+5) y x)
    (step : ∀ x, w.live (t+5) x → ∀ y, linked x y = switchLink (decide (E (t+4) x y))
      (decide (w.live (t+5) y)) (choose x y) (choose y x)) :
    let xs := ((u ++ [z]) ++ (v ++ [r])).filter fun y => decide (w.live (t+5) y)
    let next := fun (d : α → List α) x => (d x).filter (linked x)
    CycleRows w E (t+5) H h (next f) xs ∧ CycleRows w E (t+5) H h (next b) xs.reverse ∧
      ∀ x ∈ xs, ∀ y, E (t+5) x y ↔ y ∈ next f x ∨ y ∈ next b x := by
  intro xs next
  let live := fun y => decide (w.live (t+5) y)
  have all : ∀ x, live x = true → ∃ s : List α, x ∈ s ∧ s.Nodup ∧ Plans H s live f b := by
    intro x hx
    by_cases mem : x ∈ (u ++ [z]) ++ (v ++ [r])
    · exact ⟨_, mem, unique, plans⟩
    exact outside x (of_decide_eq_true hx) mem
  have installed (x : α) (hx : w.live (t+5) x) :
      (∀ y, linked x y = true ↔ y ∈ next f x ∨ y ∈ next b x) ∧
      (∀ y, y ∈ f x ∨ y ∈ b x → linked x y = live y) := by
    unfold next
    rw [funext (step x hx)]
    exact switchRows all choose targets _ (decide_eq_true hx)
  refine ⟨mergedRows a c (fun _ _ _ => ⟨z, a.segment z src ⟨u, .inr rfl⟩⟩)
    (fun _ _ _ => ⟨r, c.segment r other ⟨v, .inr rfl⟩⟩) unique pos budget keep width radius
    (fun l x d e ax => (plans l x d e (decide_eq_true ax)).1) linked actual symm
    (fun x hx y hy => (installed x hx).2 y (.inl hy)), ?_, ?_⟩
  · unfold xs next
    rw [← List.filter_reverse, List.reverse_append]
    refine mergedRows cr ar (fun _ _ _ => ⟨r, cr.segment r other ⟨v.reverse, .inl (by simp)⟩⟩)
      (fun _ _ _ => ⟨z, ar.segment z src ⟨u.reverse, .inl (by simp)⟩⟩)
      (by
        refine List.nodup_append.mpr ⟨cr.unique, ar.unique, ?_⟩
        intro x hx y hy eq
        exact (List.nodup_append.mp unique).2.2 y (List.mem_reverse.mp hy) x
          (List.mem_reverse.mp hx) eq.symm) pos budget keep width radius
      ?_ linked actual symm (fun x hx y hy => (installed x hx).2 y (.inr hy))
    intro l x d e ax
    have cut := congrArg List.reverse e
    simp only [List.reverse_append, List.reverse_reverse, List.reverse_cons,
      List.append_assoc, List.singleton_append] at cut
    simpa using (plans d.reverse x l.reverse (by simpa using cut) (decide_eq_true ax)).2
  intro x hx y
  exact (actual x y).symm.trans ((installed x (of_decide_eq_true (List.mem_filter.mp hx).2)).1 y)

/-- Without an introduction the other segment is empty. The reader itself
witnesses its empty loss charge; no designated device has to stay online. -/
theorem renewalRows [DecidableEq α] (a : CycleRows w E t H h row u)
    (pos : 0 < W) (budget : w.Budget E W k) (keep : Hold w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (linked : α → α → Bool) (actual : ∀ x y, linked x y = true ↔ E (t+5) x y)
    (symm : ∀ x y, E (t+5) x y → E (t+5) y x)
    (installed : ∀ x, w.live (t+5) x → ∀ y ∈ plan w E t H row x,
      linked x y = decide (w.live (t+5) y)) :
    CycleRows w E (t+5) H h (fun x => (plan w E t H row x).filter (linked x))
      (u.filter fun y => decide (w.live (t+5) y)) := by
  have empty : CycleRows w E t H h row [] :=
    ⟨by simp, by simp, by simp, by simp, a.symm⟩
  rw [← List.append_nil u]
  refine mergedRows a empty (by simp) ?_ (by simpa using a.unique) pos budget keep width radius
    ?_ linked actual symm installed
  · intro x _ ax
    exact ⟨x, by constructor <;> simp [ax]⟩
  intro l x r cut ax
  rw [List.append_nil] at cut
  subst u
  exact (recut l (x :: r) a).planned pos budget width radius (w.earlier (by omega) ax)

/-- A cycle not participating in the splice uses its neighbor replies unchanged.
The decision functions can still differ from simple renewal on other cycles. -/
theorem renewalPlans [DecidableEq α] {rev b : α → List α}
    (a : CycleRows w E t H h row u) (ar : CycleRows w E t H h rev u.reverse)
    (pos : 0 < W) (budget : w.Budget E W k) (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (plain : ∀ x ∈ u, w.live (t+5) x →
      f x = plan w E t H row x ∧ b x = plan w E t H rev x) :
    Plans H u (fun x => decide (w.live (t+5) x)) f b := by
  intro l x r cut ax
  obtain ⟨hf, hb⟩ := plain x (by rw [cut]; simp) (of_decide_eq_true ax)
  rw [hf, hb]
  exact a.frozenPlans ar pos budget width radius
    (alive := fun y => decide (w.live (t+5) y))
    (fun _ hy => w.earlier (by omega) (of_decide_eq_true hy)) l x r cut ax

/-- Renew both directions under the same switch as any concurrent splice.
Each survivor needs a witness for its own decisions only. -/
theorem renewalBand [DecidableEq α] {rev b : α → List α}
    (a : CycleRows w E t H h row u) (ar : CycleRows w E t H h rev u.reverse)
    (pos : 0 < W) (budget : w.Budget E W k) (keep : Hold w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (plain : ∀ x ∈ u, w.live (t+5) x →
      f x = plan w E t H row x ∧ b x = plan w E t H rev x)
    (outside : ∀ x, w.live (t+5) x → x ∉ u →
      ∃ xs, x ∈ xs ∧ xs.Nodup ∧ Plans H xs (fun y => decide (w.live (t+5) y)) f b)
    (choose : α → α → Bool) (targets : ∀ x y, choose x y = true ↔ x ≠ y ∧ (y ∈ f x ∨ y ∈ b x))
    (linked : α → α → Bool) (actual : ∀ x y, linked x y = true ↔ E (t+5) x y)
    (symm : ∀ x y, E (t+5) x y → E (t+5) y x)
    (step : ∀ x, w.live (t+5) x → ∀ y, linked x y = switchLink (decide (E (t+4) x y))
      (decide (w.live (t+5) y)) (choose x y) (choose y x)) :
    let xs := u.filter fun y => decide (w.live (t+5) y)
    let next := fun (d : α → List α) x => (d x).filter (linked x)
    CycleRows w E (t+5) H h (next f) xs ∧ CycleRows w E (t+5) H h (next b) xs.reverse ∧
      ∀ x ∈ xs, ∀ y, E (t+5) x y ↔ y ∈ next f x ∨ y ∈ next b x := by
  intro xs next
  let live := fun y => decide (w.live (t+5) y)
  have all : ∀ x, live x = true → ∃ s : List α, x ∈ s ∧ s.Nodup ∧ Plans H s live f b := by
    intro x hx
    by_cases mem : x ∈ u
    · exact ⟨_, mem, a.unique, a.renewalPlans ar pos budget width radius plain⟩
    exact outside x (of_decide_eq_true hx) mem
  have installed (x : α) (hx : w.live (t+5) x) :
      (∀ y, linked x y = true ↔ y ∈ next f x ∨ y ∈ next b x) ∧
      (∀ y, y ∈ f x ∨ y ∈ b x → linked x y = live y) := by
    unfold next
    rw [funext (step x hx)]
    exact switchRows all choose targets _ (decide_eq_true hx)
  have renew {d p : α → List α} {s : List α} (c : CycleRows w E t H h d s)
      (same : ∀ x ∈ s, w.live (t+5) x → p x = plan w E t H d x)
      (sub : ∀ x y, y ∈ p x → y ∈ f x ∨ y ∈ b x) :
      CycleRows w E (t+5) H h (next p) (s.filter live) := by
    have empty : CycleRows w E t H h d [] := ⟨by simp, by simp, by simp, by simp, c.symm⟩
    rw [← List.append_nil s]
    refine mergedRows c empty (by simp) (fun x _ ax => ⟨x, by constructor <;> simp [ax]⟩)
      (by simpa using c.unique) pos budget keep width radius ?_ linked actual symm
      (fun x hx y hy => (installed x hx).2 y (sub x y hy))
    intro l x r cut ax
    rw [List.append_nil] at cut
    rw [same x (by rw [cut]; simp) ax]
    subst s
    exact (recut l (x :: r) c).planned pos budget width radius (w.earlier (by omega) ax)
  refine ⟨renew a (fun x hx ax => (plain x hx ax).1) (fun _ _ hy => .inl hy), ?_, ?_⟩
  · unfold xs
    rw [← List.filter_reverse]
    exact renew ar (fun x hx ax => (plain x (List.mem_reverse.mp hx) ax).2) (fun _ _ hy => .inr hy)
  intro x hx y
  exact (actual x y).symm.trans ((installed x (of_decide_eq_true (List.mem_filter.mp hx).2)).1 y)

/-- A cycle with no source receives no notice, even if other cycles
are broadcasting. Exact incident links rule out an incoming shortcut. -/
theorem emptyInbox {rev : α → List α}
    (a : CycleRows w E t H h row u) (ar : CycleRows w E t H h rev u.reverse)
    (links : ∀ y ∈ u, ∀ x, E t y x ↔ x ∈ row y ∨ x ∈ rev y)
    (q : Quiet w E t) (send : α → Packet α → Prop)
    (away : ∀ x ∈ u, ∀ p, ¬ send x p) (mail : α → List (Packet α))
    (received : ∀ y p, p ∈ mail y ↔
      repeatMail w E (t+3) (repeatMail w E (t+2) send) y p)
    (y : α) (hy : y ∈ u) : mail y = [] := by
  have none : ∀ p, p ∉ mail y := by
    intro p hp
    have drop := isolated q (a.closed ar links) (fun _ _ => False) send away y hy p
    simp only [false_or] at drop
    obtain ⟨_, _, ⟨_, _, bad, _⟩, _⟩ := drop.mp ((received y p).mp hp)
    exact bad
  cases e : mail y with
  | nil => rfl
  | cons p ps => exact False.elim (none p (by simp [e]))

/-- Supply the external caller witnesses for a splice from the other
cycles covering the live population. The cover is used only in the proof. -/
theorem outsidePlans [DecidableEq α] {rev : α → List α} (merged : List α)
    (pos : 0 < W) (budget : w.Budget E W k) (q : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (send : α → Packet α → Prop) (sources : ∀ x p, send x p → x ∈ merged)
    (mail : α → List (Packet α)) (received : ∀ y p, p ∈ mail y ↔
      repeatMail w E (t+3) (repeatMail w E (t+2) send) y p)
    (cover : ∀ x, w.live t x → x ∉ merged → ∃ s : List α, x ∈ s ∧
      (∀ y ∈ s, y ∉ merged) ∧ CycleRows w E t H h row s ∧ CycleRows w E t H h rev s.reverse ∧
      ∀ y ∈ s, ∀ z, E t y z ↔ z ∈ row y ∨ z ∈ rev y)
    (x : α) (hx : w.live (t+5) x) (out : x ∉ merged) :
    ∃ s : List α, x ∈ s ∧ s.Nodup ∧ Plans H s (fun y => decide (w.live (t+5) y))
      (fun y => readMail H false y (plan w E t H row y) (mail y))
      (fun y => readMail H true y (plan w E t H rev y) (mail y)) := by
  obtain ⟨s, mem, apart, a, ar, links⟩ := cover x (w.earlier (by omega) hx) out
  refine ⟨s, mem, a.unique, a.renewalPlans ar pos budget width radius ?_⟩
  intro y hy _
  rw [a.emptyInbox ar links q send (fun z hz p hp => apart z hz (sources z p hp)) mail received y hy]
  exact ⟨rfl, rfl⟩

/-- The two stored directions and all actual incident edges, including
those to peers outside the cycle. The order itself is a proof witness. -/
def Band (w : Mesh.World α) (E : Nat → α → α → Prop) (t H h : Nat)
    (row rev : α → List α) (s : List α) : Prop :=
  CycleRows w E t H h row s ∧ CycleRows w E t H h rev s.reverse ∧
    ∀ x ∈ s, ∀ y, E t x y ↔ y ∈ row x ∨ y ∈ rev x

/-- One splice and all concurrent independent renewals. The same mailbox,
switch and loss history serve every cycle, even one losing all its members. -/
theorem epochCover [DecidableEq α] {rev b : α → List α} {z r : α}
    (a : Band w E t H h row rev (u ++ [z])) (c : Band w E t H h row rev (v ++ [r]))
    (src : w.live (t+5) z) (other : w.live (t+5) r)
    (unique : ((u ++ [z]) ++ (v ++ [r])).Nodup)
    (rest : List α → Prop)
    (apart : ∀ s, rest s → (∀ y ∈ s, y ∉ (u ++ [z]) ++ (v ++ [r])) ∧ Band w E t H h row rev s)
    (cover : ∀ x, w.live t x → x ∉ (u ++ [z]) ++ (v ++ [r]) → ∃ s, rest s ∧ x ∈ s)
    (pos : 0 < W) (budget : w.Budget E W k) (q : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (mail : α → List (Packet α))
    (received : ∀ y p, p ∈ mail y ↔
      repeatMail w E (t+3) (repeatMail w E (t+2) (fun x p =>
        exchange w t H z r (plan w E t H row r) (plan w E t H rev r) x p ∨
        exchange w t H r z (plan w E t H row z) (plan w E t H rev z) x p)) y p)
    (forward : f = fun x => readMail H false x (plan w E t H row x) (mail x))
    (backward : b = fun x => readMail H true x (plan w E t H rev x) (mail x))
    (choose : α → α → Bool) (targets : ∀ x y, choose x y = true ↔ x ≠ y ∧ (y ∈ f x ∨ y ∈ b x))
    (linked : α → α → Bool) (actual : ∀ x y, linked x y = true ↔ E (t+5) x y)
    (symm : ∀ x y, E (t+5) x y → E (t+5) y x)
    (step : ∀ x, w.live (t+5) x → ∀ y, linked x y = switchLink (decide (E (t+4) x y))
      (decide (w.live (t+5) y)) (choose x y) (choose y x)) :
    let next := fun (d : α → List α) x => (d x).filter (linked x)
    let family := fun s => s = (u ++ [z]) ++ (v ++ [r]) ∨ rest s
    let survivors := fun s : List α => s.filter fun x => decide (w.live (t+5) x)
    (∀ s, family s → Band w E (t+5) H h (next f) (next b) (survivors s)) ∧
    ∀ x, w.live (t+5) x → ∃ s, family s ∧ x ∈ survivors s := by
  subst f b
  intro next family survivors
  let m := (u ++ [z]) ++ (v ++ [r])
  let send := fun x p => exchange w t H z r (plan w E t H row r) (plan w E t H rev r) x p ∨
    exchange w t H r z (plan w E t H row z) (plan w E t H rev z) x p
  have sources : ∀ x p, send x p → x ∈ m := by
    rintro x p (h₁ | h₂)
    · simp [m, h₁.1]
    · simp [m, h₂.1]
  have links : ∀ y ∈ m, ∀ x, E t y x ↔ x ∈ row y ∨ x ∈ rev y := by
    intro y hy
    exact (List.mem_append.mp hy).elim (a.2.2 y) (c.2.2 y)
  have plans := mergedPlans a.1 a.2.1 c.1 c.2.1 links unique pos budget q width radius src other
    (alive := fun x => decide (w.live (t+5) x))
    (fun _ hx => w.earlier (by omega) (of_decide_eq_true hx)) mail received
  have out := outsidePlans (row := row) (rev := rev) m pos budget q width radius send sources
    mail received (by
      intro x hx ex
      obtain ⟨s, hs, mem⟩ := cover x hx ex
      exact ⟨s, mem, apart s hs⟩)
  constructor
  · rintro s (rfl | hs)
    · exact mergedBand a.1 a.2.1 c.1 c.2.1 src other unique pos budget q.hold width radius
        plans out choose targets linked actual symm step
    obtain ⟨sep, d, dr, edges⟩ := apart s hs
    refine renewalBand d dr pos budget q.hold width radius ?_ ?_ choose targets linked actual symm step
    · intro x hx _
      rw [d.emptyInbox dr edges q send (fun y hy p hp => sep y hy (sources y p hp)) mail received x hx]
      exact ⟨rfl, rfl⟩
    intro x hx _
    by_cases mem : x ∈ m
    · exact ⟨m, mem, unique, plans⟩
    exact out x hx mem
  intro x hx
  by_cases mem : x ∈ m
  · exact ⟨m, .inl rfl, List.mem_filter.mpr ⟨mem, decide_eq_true hx⟩⟩
  obtain ⟨s, hs, hxs⟩ := cover x (w.earlier (by omega) hx) mem
  exact ⟨s, .inr hs, List.mem_filter.mpr ⟨hxs, decide_eq_true hx⟩⟩

/-- Moving the cut changes neither device state nor links. -/
theorem atIntroducer {rev : α → List α} {z : α}
    (a : Band w E t H h row rev xs) (hz : z ∈ xs) :
    ∃ u, Band w E t H h row rev (u ++ [z]) ∧ ∀ x, x ∈ u ++ [z] ↔ x ∈ xs := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hz
  have eq : l ++ z :: r = (l ++ [z]) ++ r := by simp
  rw [eq] at a ⊢
  have same : ∀ x, x ∈ (r ++ l) ++ [z] ↔ x ∈ (l ++ [z]) ++ r := by
    intro x
    rw [List.append_assoc r, List.mem_append, List.mem_append (s := l ++ [z])]
    exact or_comm
  refine ⟨r ++ l, ⟨?_, ?_, fun x hx => a.2.2 x ((same x).mp hx)⟩, same⟩
  · rw [List.append_assoc r]
    exact recut _ _ a.1
  have back := a.2.1
  rw [List.reverse_append] at back
  rw [List.append_assoc r, List.reverse_append]
  exact recut _ _ back

/-- Filtering cannot create overlap, even if several cycles become empty. -/
theorem survivorSeparation (m : List α) (rest : List α → Prop)
    (apart : ∀ s, rest s → ∀ x ∈ s, x ∉ m)
    (sep : ∀ s, rest s → ∀ d, rest d → ∀ x ∈ s, x ∈ d → s = d)
    (live : α → Bool) :
    let next := fun u => ∃ s : List α, (s = m ∨ rest s) ∧ u = s.filter live
    ∀ u, next u → ∀ v, next v → ∀ x ∈ u, x ∈ v → u = v := by
  rintro next u ⟨s, hs, rfl⟩ v ⟨d, hd, rfl⟩ x hx hy
  have a := (List.mem_filter.mp hx).1
  have b := (List.mem_filter.mp hy).1
  rcases hs with rfl | hs <;> rcases hd with rfl | hd
  · rfl
  · exact (apart d hd x b a).elim
  · exact (apart s hs x a b).elim
  · rw [sep s hs d hd x a b]

/-- The family is a proof witness, not a directory supplied to devices. -/
structure Partition (w : Mesh.World α) (E : Nat → α → α → Prop) (t H h : Nat)
    (row rev : α → List α) (parts : List α → Prop) : Prop where
  installed : ∀ s, parts s → Band w E t H h row rev s
  cover : ∀ x, w.live t x → ∃ s, parts s ∧ x ∈ s
  separate : ∀ s, parts s → ∀ d, parts d → ∀ x ∈ s, x ∈ d → s = d

/-- Pick either input from the current partition. The output is another partition
with the two selected memberships united, restricted to switch survivors. -/
theorem Partition.merge [DecidableEq α] {rev b : α → List α} {z r : α}
    {parts : List α → Prop} (p : Partition w E t H h row rev parts)
    (distinct : ∀ s, parts s → z ∈ s → r ∉ s)
    (src : w.live (t+5) z) (other : w.live (t+5) r)
    (pos : 0 < W) (budget : w.Budget E W k) (q : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (mail : α → List (Packet α))
    (received : ∀ y p, p ∈ mail y ↔
      repeatMail w E (t+3) (repeatMail w E (t+2) (fun x p =>
        exchange w t H z r (plan w E t H row r) (plan w E t H rev r) x p ∨
        exchange w t H r z (plan w E t H row z) (plan w E t H rev z) x p)) y p)
    (forward : f = fun x => readMail H false x (plan w E t H row x) (mail x))
    (backward : b = fun x => readMail H true x (plan w E t H rev x) (mail x))
    (choose : α → α → Bool) (targets : ∀ x y, choose x y = true ↔ x ≠ y ∧ (y ∈ f x ∨ y ∈ b x))
    (linked : α → α → Bool) (actual : ∀ x y, linked x y = true ↔ E (t+5) x y)
    (symm : ∀ x y, E (t+5) x y → E (t+5) y x)
    (step : ∀ x, w.live (t+5) x → ∀ y, linked x y = switchLink (decide (E (t+4) x y))
      (decide (w.live (t+5) y)) (choose x y) (choose y x)) :
    let next := fun (d : α → List α) x => (d x).filter (linked x)
    let keep := fun x => decide (w.live (t+5) x)
    ∃ a c m, parts a ∧ z ∈ a ∧ parts c ∧ r ∈ c ∧ (∀ x, x ∈ m ↔ x ∈ a ∨ x ∈ c) ∧
      Partition w E (t+5) H h (next f) (next b)
        (fun u => ∃ s : List α, (s = m ∨ parts s ∧ s ≠ a ∧ s ≠ c) ∧ u = s.filter keep) := by
  intro next keep
  obtain ⟨a, ha, hz⟩ := p.cover z (w.earlier (by omega) src)
  obtain ⟨c, hc, hr⟩ := p.cover r (w.earlier (by omega) other)
  obtain ⟨u, au, left⟩ := atIntroducer (p.installed a ha) hz
  obtain ⟨v, cv, right⟩ := atIntroducer (p.installed c hc) hr
  let m := (u ++ [z]) ++ (v ++ [r])
  have mem : ∀ x, x ∈ m ↔ x ∈ a ∨ x ∈ c := fun x =>
    List.mem_append.trans (or_congr (left x) (right x))
  have nd : m.Nodup := by
    refine List.nodup_append.mpr ⟨au.1.unique, cv.1.unique, ?_⟩
    rintro x hx y hy rfl
    have eq := p.separate a ha c hc x ((left x).mp hx) ((right x).mp hy)
    exact distinct a ha hz (eq.symm ▸ hr)
  let rest := fun s => parts s ∧ s ≠ a ∧ s ≠ c
  have away : ∀ s, rest s → ∀ x ∈ s, x ∉ m := by
    intro s hs x hx hm
    exact ((mem x).mp hm).elim (fun h => hs.2.1 (p.separate s hs.1 a ha x hx h))
      (fun h => hs.2.2 (p.separate s hs.1 c hc x hx h))
  have cover : ∀ x, w.live t x → x ∉ m → ∃ s, rest s ∧ x ∈ s := by
    intro x hx ex
    obtain ⟨s, hs, hxs⟩ := p.cover x hx
    exact ⟨s, ⟨hs, fun e => ex ((mem x).mpr (.inl (e ▸ hxs))),
      fun e => ex ((mem x).mpr (.inr (e ▸ hxs)))⟩, hxs⟩
  obtain ⟨bands, all⟩ := epochCover au cv src other nd rest
    (fun s hs => ⟨away s hs, p.installed s hs.1⟩) cover pos budget q width radius mail received
    forward backward choose targets linked actual symm step
  refine ⟨a, c, m, ha, hz, hc, hr, mem, ?_, ?_,
    survivorSeparation m rest away (fun s hs d hd => p.separate s hs.1 d hd.1) keep⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact bands s hs
  intro x hx
  obtain ⟨s, hs, hxs⟩ := all x hx
  exact ⟨s.filter keep, ⟨s, hs, rfl⟩, hxs⟩

/-- Without an introduction every cycle renews from its own replies. No peer
needs protection, even in a cycle produced by the preceding switch. -/
theorem Partition.refresh [DecidableEq α] {rev : α → List α}
    {parts : List α → Prop} (p : Partition w E t H h row rev parts)
    (pos : 0 < W) (budget : w.Budget E W k) (hold : Hold w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (choose : α → α → Bool) (targets : ∀ x y, choose x y = true ↔
      x ≠ y ∧ (y ∈ plan w E t H row x ∨ y ∈ plan w E t H rev x))
    (linked : α → α → Bool) (actual : ∀ x y, linked x y = true ↔ E (t+5) x y)
    (symm : ∀ x y, E (t+5) x y → E (t+5) y x)
    (step : ∀ x, w.live (t+5) x → ∀ y, linked x y = switchLink (decide (E (t+4) x y))
      (decide (w.live (t+5) y)) (choose x y) (choose y x)) :
    let next := fun (d : α → List α) x => (plan w E t H d x).filter (linked x)
    let keep := fun x => decide (w.live (t+5) x)
    Partition w E (t+5) H h (next row) (next rev)
      (fun u => ∃ s : List α, parts s ∧ u = s.filter keep) := by
  intro next keep
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a, ar, _⟩ := p.installed s hs
    refine renewalBand (f := plan w E t H row) (b := plan w E t H rev)
      a ar pos budget hold width radius (fun _ _ _ => ⟨rfl, rfl⟩) ?_
      choose targets linked actual symm step
    intro x hx _
    obtain ⟨d, hd, mem⟩ := p.cover x (w.earlier (by omega) hx)
    obtain ⟨c, cr, _⟩ := p.installed d hd
    exact ⟨d, mem, c.unique, c.renewalPlans cr pos budget width radius
      (fun _ _ _ => ⟨rfl, rfl⟩)⟩
  · intro x hx
    obtain ⟨s, hs, mem⟩ := p.cover x (w.earlier (by omega) hx)
    exact ⟨s.filter keep, ⟨s, hs, rfl⟩, List.mem_filter.mpr ⟨mem, decide_eq_true hx⟩⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨d, hd, rfl⟩ x hx hy
  exact congrArg (List.filter keep) (p.separate s hs d hd x
    (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1)

/-- Read the local founding roster from just past self, wrapping once. -/
def foundingRow [DecidableEq α] (x : α) (s : List α) : List α :=
  s.drop (s.idxOf x + 1) ++ s.take (s.idxOf x)

private theorem foundingSplit [DecidableEq α] (x : α) (a b : List α)
    (fresh : x ∉ a) : (a ++ x :: b).idxOf x = a.length := by
  induction a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at fresh
    simp [List.idxOf_cons, Ne.symm fresh.1, ih fresh.2]

private theorem foundingView [DecidableEq α] (s : List α) (nd : s.Nodup)
    (i : Nat) (hi : i < s.length) :
    foundingRow s[i] s = s.drop (i+1) ++ s.take i ∧
    ∀ y, y ∈ foundingRow s[i] s ↔ y ∈ s ∧ y ≠ s[i] := by
  have split := List.take_append_drop i s
  rw [List.drop_eq_getElem_cons hi] at split
  generalize s[i] = x, s.take i = a, s.drop (i+1) = b at split ⊢
  rw [← split] at nd ⊢
  obtain ⟨_, hb, dis⟩ := List.nodup_append.mp nd
  have ha : x ∉ a := fun hx => dis x hx x (by simp) rfl
  have hn := (List.nodup_cons.mp hb).1
  have eq : foundingRow x (a ++ x :: b) = b ++ a := by
    simp [foundingRow, foundingSplit x a b ha, List.drop_add_one_eq_tail_drop]
  rw [eq]
  refine ⟨rfl, fun y => ?_⟩
  by_cases e : y = x
  · simp [e, ha, hn]
  · simp [e, or_comm]

private theorem foundingCycle [DecidableEq α] {s : List α} {localIDs : α → List α}
    (nd : s.Nodup) (live : ∀ x ∈ s, w.live 0 x)
    (roster : ∀ x ∈ s, localIDs x = s)
    (edges : ∀ x ∈ s, ∀ y, E 0 x y ↔ y ∈ s ∧ y ≠ x)
    (sym : ∀ x y, E 0 x y → E 0 y x) (size : s.length ≤ H+1) (le : h ≤ H) :
    CycleRows w E 0 H h (fun x => foundingRow x (localIDs x)) s ∧
    ∀ x ∈ s, ∀ y, E 0 x y ↔ y ∈ foundingRow x (localIDs x) := by
  have exactRow : ∀ x ∈ s, ∀ y, E 0 x y ↔ y ∈ foundingRow x (localIDs x) := by
    intro x hx y
    rw [roster x hx, edges x hx]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ((foundingView s nd i hi).2 y).symm
  refine ⟨⟨nd, live, ?_, fun x hx y hy => (exactRow x hx y).mpr hy, sym⟩, exactRow⟩
  intro i hi
  refine ⟨H, le, Nat.le_refl _, ?_⟩
  rw [roster _ (List.getElem_mem hi), (foundingView s nd i hi).1]
  exact (List.take_of_length_le (by simp; omega)).symm

/-- Each device starts with its own group's IDs in common sorted order.
No device needs to know the other groups or perform an initial dial. -/
theorem Partition.founding [DecidableEq α] {parts : List α → Prop}
    (localIDs : α → List α) (le : h ≤ H)
    (cover : ∀ x, w.live 0 x → ∃ s, parts s ∧ x ∈ s)
    (groups : ∀ s, parts s → s.Nodup ∧ s.length ≤ H+1 ∧
      ∀ x ∈ s, w.live 0 x ∧ localIDs x = s ∧ ∀ y, E 0 x y ↔ y ∈ s ∧ y ≠ x)
    (online : ∀ x y, E 0 x y → w.live 0 x) :
    Partition w E 0 H h (fun x => foundingRow x (localIDs x))
      (fun x => foundingRow x (localIDs x).reverse) parts := by
  refine ⟨?_, cover, fun s hs d hd x hx hy =>
    ((groups s hs).2.2 x hx).2.1.symm.trans ((groups d hd).2.2 x hy).2.1⟩
  have sym : ∀ x y, E 0 x y → E 0 y x := by
    intro x y e
    obtain ⟨s, hs, hx⟩ := cover x (online x y e)
    have g := (groups s hs).2.2
    obtain ⟨hy, ne⟩ := ((g x hx).2.2 y).mp e
    exact ((g y hy).2.2 x).mpr ⟨hx, Ne.symm ne⟩
  intro s hs
  obtain ⟨nd, size, g⟩ := groups s hs
  obtain ⟨f, ef⟩ := foundingCycle (localIDs := localIDs) nd (fun x hx => (g x hx).1)
    (fun x hx => (g x hx).2.1) (fun x hx => (g x hx).2.2) sym size le
  obtain ⟨b, eb⟩ := foundingCycle (localIDs := fun x => (localIDs x).reverse)
    (s := s.reverse) ((List.reverse_perm s).symm.nodup nd) (fun x hx => (g x (List.mem_reverse.mp hx)).1)
    (fun x hx => congrArg List.reverse (g x (List.mem_reverse.mp hx)).2.1)
    (fun x hx y => by simpa using (g x (List.mem_reverse.mp hx)).2.2 y)
    sym (by simpa using size) le
  refine ⟨f, b, fun x hx y => ?_⟩
  simp only [← ef x hx y, ← eb x (List.mem_reverse.mpr hx) y, or_self]

def together (parts : List α → Prop) (x y : α) : Prop :=
  ∃ s, parts s ∧ x ∈ s ∧ y ∈ s

def unite (rel : α → α → Prop) (z r x y : α) : Prop :=
  rel x y ∨ (rel x z ∧ rel y r) ∨ (rel x r ∧ rel y z)

/-- History tracks obligations independently of the cyclic orders. Departed
IDs may remain in this relation; only surviving pairs need installed rows. -/
inductive History [DecidableEq α] (w : Mesh.World α) (E : Nat → α → α → Prop) (H : Nat)
    (groups : List α → Prop) (slots : Nat → Option (α × α)) :
    Nat → (α → List α) → (α → List α) → (α → α → Prop) → Prop where
  | start (ids : α → List α)
      (cover : ∀ x, w.live 0 x → ∃ s, groups s ∧ x ∈ s)
      (init : ∀ s, groups s → s.Nodup ∧ s.length ≤ H+1 ∧
        ∀ x ∈ s, w.live 0 x ∧ ids x = s ∧ ∀ y, E 0 x y ↔ y ∈ s ∧ y ≠ x)
      (online : ∀ x y, E 0 x y → w.live 0 x) :
      History w E H groups slots 0 (fun x => foundingRow x (ids x))
        (fun x => foundingRow x (ids x).reverse) (together groups)
  | advance {t row rev rel} (prior : History w E H groups slots t row rev rel)
      (q : Quiet w E t) (f b : α → List α) (out : α → α → Prop)
      (event : (slots (t/5) = none ∧ f = plan w E t H row ∧ b = plan w E t H rev ∧ out = rel) ∨
        ∃ z r, ∃ mail : α → List (Packet α), ¬rel z r ∧ w.live (t+5) z ∧ w.live (t+5) r ∧
          slots (t/5) = some (z,r) ∧
          (∀ y p, p ∈ (mail y : List (Packet α)) ↔
            repeatMail w E (t+3) (repeatMail w E (t+2) (fun x p =>
              exchange w t H z r (plan w E t H row r) (plan w E t H rev r) x p ∨
              exchange w t H r z (plan w E t H row z) (plan w E t H rev z) x p)) y p) ∧
          f = (fun x => readMail H false x (plan w E t H row x) (mail x)) ∧
          b = (fun x => readMail H true x (plan w E t H rev x) (mail x)) ∧ out = unite rel z r)
      (choose linked : α → α → Bool)
      (targets : ∀ x y, choose x y = true ↔ x ≠ y ∧ (y ∈ f x ∨ y ∈ b x))
      (actual : ∀ x y, linked x y = true ↔ E (t+5) x y)
      (symm : ∀ x y, E (t+5) x y → E (t+5) y x)
      (step : ∀ x, w.live (t+5) x → ∀ y, linked x y = switchLink (decide (E (t+4) x y))
        (decide (w.live (t+5) y)) (choose x y) (choose y x)) :
      History w E H groups slots (t+5) (fun x => (f x).filter (linked x))
        (fun x => (b x).filter (linked x)) out

private theorem filteredTogether (parts : List α → Prop) (keep : α → Bool)
    {x y : α} (hx : keep x) (hy : keep y) :
    together (fun u => ∃ s : List α, parts s ∧ u = s.filter keep) x y ↔ together parts x y := by
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, a, b⟩
    exact ⟨s, hs, (List.mem_filter.mp a).1, (List.mem_filter.mp b).1⟩
  · rintro ⟨s, hs, a, b⟩
    exact ⟨_, ⟨s, hs, rfl⟩, List.mem_filter.mpr ⟨a, hx⟩, List.mem_filter.mpr ⟨b, hy⟩⟩

variable {groups : List α → Prop} {slots : Nat → Option (α × α)}

/-- One budget on the entire edge trace, including every previous switch. -/
theorem History.reserves [DecidableEq α] {rev : α → List α} {rel : α → α → Prop}
    (run : History w E H groups slots t row rev rel) (pos : 0 < W) (budget : w.Budget E W k)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k) :
    ∃ parts, Partition w E t H h row rev parts ∧
      ∀ x y, w.live t x → w.live t y → (together parts x y ↔ rel x y) := by
  induction run with
  | start ids cv init on =>
    exact ⟨groups, Partition.founding ids (by omega) cv init on, fun _ _ _ _ => Iff.rfl⟩
  | @advance t row rev rel prior q f b out event choose linked targets actual symm step ih =>
    obtain ⟨parts, p, eq⟩ := ih
    let keep := fun x => decide (w.live (t+5) x)
    rcases event with ⟨_, rfl, rfl, rfl⟩ | ⟨z, r, mail, diff, hz, hr, _, recv, fw, bw, rfl⟩
    · refine ⟨_, p.refresh pos budget q.hold width radius choose targets linked actual symm step, ?_⟩
      intro x y hx hy
      exact (filteredTogether parts keep (decide_eq_true hx) (decide_eq_true hy)).trans
        (eq x y (w.earlier (by omega) hx) (w.earlier (by omega) hy))
    have old := fun x (hx : w.live (t+5) x) => w.earlier (show t ≤ t+5 by omega) hx
    have distinct : ∀ s, parts s → z ∈ s → r ∉ s := fun s hs a c =>
      diff ((eq z r (old z hz) (old r hr)).mp ⟨s, hs, a, c⟩)
    obtain ⟨a,c,m,ha,za,hc,rc,mem,next⟩ := p.merge distinct hz hr pos budget q width radius
      mail recv fw bw choose targets linked actual symm step
    refine ⟨_, next, ?_⟩
    intro x y hx hy
    have atPart : ∀ d, parts d → ∀ u ∈ d, w.live (t+5) u → ∀ v, w.live (t+5) v →
        (rel v u ↔ v ∈ d) := by
      intro d hd u hu lu v lv
      rw [← eq v u (old v lv) (old u lu)]
      constructor
      · rintro ⟨s, hs, vs, us⟩
        rwa [← p.separate s hs d hd u us hu]
      · exact fun hv => ⟨d,hd,hv,hu⟩
    rw [filteredTogether _ keep (decide_eq_true hx) (decide_eq_true hy), unite,
      ← eq x y (old x hx) (old y hy), atPart a ha z za hz x hx, atPart c hc r rc hr y hy,
      atPart c hc r rc hr x hx, atPart a ha z za hz y hy]
    constructor
    · rintro ⟨s, rfl | hs, xs, ys⟩
      · rcases (mem x).mp xs with xa | xc <;> rcases (mem y).mp ys with ya | yc
        · exact .inl ⟨a, ha, xa, ya⟩
        · exact .inr (.inl ⟨xa,yc⟩)
        · exact .inr (.inr ⟨xc,ya⟩)
        · exact .inl ⟨c,hc,xc,yc⟩
      · exact .inl ⟨s,hs.1,xs,ys⟩
    have merged : x ∈ a ∨ x ∈ c → y ∈ a ∨ y ∈ c →
        together (fun s => s = m ∨ parts s ∧ s ≠ a ∧ s ≠ c) x y :=
      fun u v => ⟨m,.inl rfl,(mem x).mpr u,(mem y).mpr v⟩
    rintro (⟨s,hs,xs,ys⟩ | ⟨xa,yc⟩ | ⟨xc,ya⟩)
    · by_cases sa : s = a
      · subst s; exact merged (.inl xs) (.inl ys)
      by_cases sc : s = c
      · subst s; exact merged (.inr xs) (.inr ys)
      exact ⟨s,.inr ⟨hs,sa,sc⟩,xs,ys⟩
    · exact merged (.inl xa) (.inr yc)
    · exact merged (.inr xc) (.inl ya)

private theorem prepend {G : α → α → Prop} {x y z : α} (e : G x y)
    (p : Mesh.Path G y z) : Mesh.Path G x z := by
  induction p with
  | here => exact .step .here e
  | step _ edge ih => exact .step ih edge

open Classical in
/-- Cross the old order in either direction using only links still open at
one snapshot. A full forward block cannot have disappeared. -/
theorem spanPaths (c : CycleRows w E t H h row xs) (pos : 0 < W)
    (budget : w.Budget E W k) (hold : Hold w E t) (n : Nat) (hn : n < 5)
    (wide : n*k < h) (i j : Nat) (a : i < xs.length) (b : j < xs.length)
    (le : i ≤ j) (u : w.live (t+n) xs[i]) (v : w.live (t+n) xs[j]) :
    Mesh.Path (E (t+n)) xs[i] xs[j] ∧ Mesh.Path (E (t+n)) xs[j] xs[i] := by
  by_cases same : i = j
  · subst j; exact ⟨.here,.here⟩
  have next : ∃ d, ∃ hd : d < xs.length, i < d ∧ d ≤ j ∧ d ≤ i+h ∧ w.live (t+n) xs[d] := by
    by_cases close : j ≤ i+h
    · exact ⟨j,b,by omega,Nat.le_refl j,close,v⟩
    let block := (xs.drop (i+1)).take h
    have locate : ∀ y ∈ block, ∃ d, ∃ hd : d < xs.length, i < d ∧ d ≤ i+h ∧ xs[d] = y := by
      intro y hy
      obtain ⟨r, hr, eq⟩ := List.mem_iff_getElem.mp hy
      unfold block at eq hr
      rw [List.getElem_take, List.getElem_drop] at eq
      rw [List.length_take, List.length_drop] at hr
      exact ⟨i+1+r,by omega,by omega,by omega,eq⟩
    have sub : block.Sublist xs := (List.take_sublist _ _).trans (List.drop_sublist _ _)
    have count := starLoss pos budget xs[i] block (c.unique.sublist sub) u
      (fun y hy => c.live y (sub.subset hy)) (by
        intro r hr y hy _ alive
        obtain ⟨d,hd,lt,near,rfl⟩ := locate y hy
        exact hold.untilSwitch (c.ahead i d a hd lt near) r (by omega) (w.earlier (by omega) u) alive)
    have len : block.length = h := by simp only [block,List.length_take,List.length_drop]; omega
    rw [len] at count
    have nonempty : 0 < (block.filter fun y => decide (w.live (t+n) y)).length := by omega
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos nonempty)
    obtain ⟨mem,alive⟩ := List.mem_filter.mp hy
    obtain ⟨d,hd,lt,near,rfl⟩ := locate y mem
    exact ⟨d,hd,lt,by omega,near,of_decide_eq_true alive⟩
  obtain ⟨d,hd,lt,bound,near,alive⟩ := next
  have edge := c.ahead i d a hd lt near
  obtain ⟨fw,bw⟩ := spanPaths c pos budget hold n hn wide d j hd b bound alive v
  exact ⟨prepend (hold.untilSwitch edge n hn u alive) fw,
    .step bw (hold.untilSwitch (c.symm _ _ edge) n hn alive u)⟩
termination_by j-i

/-- All surviving pairs already joined at the boundary have simultaneous
ordinary paths, including on the last snapshot before the next switch. -/
theorem History.paths [DecidableEq α] {rev : α → List α} {rel : α → α → Prop}
    (run : History w E H groups slots t row rev rel) (pos : 0 < W) (budget : w.Budget E W k)
    (width : 25*k+1 ≤ H) (hold : Hold w E t) (n : Nat) (hn : n < 5)
    (x y : α) (hx : w.live (t+n) x) (hy : w.live (t+n) y) (joined : rel x y) :
    Mesh.Path (E (t+n)) x y := by
  obtain ⟨parts,p,eq⟩ := run.reserves pos budget width rfl
  obtain ⟨s,hs,xs',ys'⟩ := (eq x y (w.earlier (by omega) hx) (w.earlier (by omega) hy)).mpr joined
  obtain ⟨i,a,rfl⟩ := List.mem_iff_getElem.mp xs'
  obtain ⟨j,b,rfl⟩ := List.mem_iff_getElem.mp ys'
  have wide : n*k < H-10*k := by have := Nat.mul_le_mul_right k (show n ≤ 4 by omega); omega
  have paths := (p.installed s hs).1.spanPaths pos budget hold n hn wide
  by_cases le : i ≤ j
  · exact (paths i j a b le hx hy).1
  · exact (paths j i b a (by omega) hy hx).2

/-- At every snapshot strictly before the final boundary, recover the actual
start of the covering epoch. Its installed reserve is less than five rounds
old. The next transition supplies retention; the observer need not assume it. -/
theorem History.covering [DecidableEq α] {rev : α → List α} {rel : α → α → Prop}
    (run : History w E H groups slots t row rev rel) (pos : 0 < W) (budget : w.Budget E W k)
    (width : 25*k+1 ≤ H) (s : Nat) (before : s < t) :
    ∃ a f b joined parts, a ≤ s ∧ s < a+5 ∧ a+5 ≤ t ∧
      History w E H groups slots a f b joined ∧ Partition w E a H (H-10*k) f b parts ∧
      (∀ x y, joined x y → rel x y) ∧
      ∀ x y, w.live s x → w.live s y → joined x y → Mesh.Path (E s) x y := by
  induction run with
  | start => omega
  | @advance t row rev rel prior q f b out event choose linked targets actual symm step ih =>
    have persists : ∀ x y, rel x y → out x y := by
      intro x y hxy
      rcases event with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
      · exact hxy
      · exact Or.inl hxy
    by_cases early : s < t
    · obtain ⟨a,u,v,j,p,lo,hi,done,hist,part,sub,path⟩ := ih early
      exact ⟨a,u,v,j,p,lo,hi,by omega,hist,part,fun x y hxy => persists x y (sub x y hxy),path⟩
    obtain ⟨parts,p,_⟩ := prior.reserves pos budget width rfl
    refine ⟨t,row,rev,rel,parts,by omega,before,Nat.le_refl _,prior,p,persists,?_⟩
    have paths := prior.paths pos budget width q.hold (s-t) (by omega)
    rwa [Nat.add_sub_of_le (by omega : t ≤ s)] at paths

/-- The first aligned start never requires a longer introduction, and the
next introduction at the deadline cannot reuse this same work interval. -/
def aligned (c : Nat) := (c+4)/5*5

theorem phaseBounds (c : Nat) :
    c ≤ aligned c ∧ aligned c % 5 = 0 ∧ aligned c + 5 ≤ c + 9 ∧
    c + 9 < aligned c + 10 ∧ aligned c + 5 ≤ aligned (c+9) ∧
    ∀ a, c ≤ a → a % 5 = 0 → aligned c ≤ a := by
  unfold aligned
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro a lo div
  omega

/-- The external pair obligation after n switches. This uses only founding
membership and the scheduled introductions, never the installed graph. -/
def required (groups : List α → Prop) (slots : Nat → Option (α × α)) : Nat → α → α → Prop
  | 0 => together groups
  | n+1 => match slots n with
    | none => required groups slots n
    | some (z,r) => unite (required groups slots n) z r

theorem History.schedule [DecidableEq α] {rev : α → List α} {rel : α → α → Prop}
    (run : History w E H groups slots t row rev rel) :
    t % 5 = 0 ∧ rel = required groups slots (t/5) := by
  induction run with
  | start => exact ⟨rfl,rfl⟩
  | @advance t row rev rel prior q f b out event choose linked targets actual symm step ih =>
    refine ⟨by omega, ?_⟩
    rw [show (t+5)/5 = t/5+1 by omega, required]
    rcases event with ⟨slot, _, _, rfl⟩ | ⟨z, r, _, _, _, _, slot, _, _, _, rfl⟩
    · simp [slot, ih.2]
    · simp [slot, ih.2]

theorem required_mono {i j : Nat} {x y : α} (le : i ≤ j)
    (pair : required groups slots i x y) : required groups slots j x y := by
  induction le with
  | refl => exact pair
  | @step n _ ih =>
    rw [required]
    cases slots n with
    | none => exact ih
    | some p => exact Or.inl ih

/-- A scheduled introduction gives continuous paths from its switch, even
if the next introduction starts at the deadline and both old contacts leave. -/
theorem History.crossing [DecidableEq α] {rev : α → List α} {rel : α → α → Prop}
    (run : History w E H groups slots t row rev rel) (pos : 0 < W) (budget : w.Budget E W k)
    (width : 25*k+1 ≤ H) (c : Nat) (z r x y : α)
    (slot : slots ((c+4)/5) = some (z,r))
    (left : required groups slots ((c+4)/5) x z)
    (right : required groups slots ((c+4)/5) y r) :
    c ≤ aligned c + 5 ∧ aligned c + 5 ≤ c+9 ∧
    ∀ s, aligned c + 5 ≤ s → s < t → w.live s x → w.live s y → Mesh.Path (E s) x y := by
  obtain ⟨lo,_,hi,_⟩ := phaseBounds c
  refine ⟨by omega, hi, ?_⟩
  intro s after before hx hy
  obtain ⟨a,_,_,joined,_,_,near,_,hist,_,_,path⟩ := run.covering pos budget width s before
  obtain ⟨div,eq⟩ := hist.schedule
  apply path x y hx hy
  rw [eq]
  apply required_mono (i := (c+4)/5+1) (by unfold aligned at after; omega)
  rw [required, slot]
  exact Or.inr (Or.inl ⟨left,right⟩)

/-- A proof-side projection of round events. At boundary zero only round
zero qualifies. No device needs access to other devices' introductions. -/
def assign (starts : Nat → Option (α × α)) (n : Nat) :=
  ((List.range' (n*5-4) 5).find? fun c =>
    decide ((c+4)/5 = n) && (starts c).isSome).bind starts

variable {starts : Nat → Option (α × α)}

/-- Sequential introductions can start exactly at the previous deadline. -/
def Sequential (starts : Nat → Option (α × α)) : Prop :=
  ∀ c d, c < d → (starts c).isSome → (starts d).isSome → c+9 ≤ d

theorem assigned (seq : Sequential starts) {n : Nat} {p : α × α} :
    assign starts n = some p ↔ ∃ c, starts c = some p ∧ (c+4)/5 = n := by
  unfold assign
  cases h : (List.range' (n*5-4) 5).find? (fun c =>
      decide ((c+4)/5 = n) && (starts c).isSome) with
  | none =>
    refine ⟨by simp, ?_⟩
    rintro ⟨c,ev,eq⟩
    have mem : c ∈ List.range' (n*5-4) 5 := by
      rw [List.mem_range']
      exact ⟨c-(n*5-4), by omega, by omega⟩
    exact False.elim (List.find?_eq_none.mp h c mem (by simp [ev,eq]))
  | some d =>
    have ok := List.find?_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    change starts d = some p ↔ _
    refine ⟨fun ev => ⟨d,ev,ok.1⟩, ?_⟩
    rintro ⟨c,ev,eq⟩
    have yes : (starts c).isSome := by simp [ev]
    rcases Nat.lt_trichotomy c d with lt|rfl|gt
    · have := seq c d lt yes ok.2
      omega
    · exact ev
    · have := seq d c gt ok.2 yes
      omega

/-- The selected exchange uses the temporary channel during its lifetime.
Both endpoints are still present at installation, including a last-tick switch. -/
theorem assignedProtection (seq : Sequential starts)
    (guarded : ∀ c z r, starts c = some (z,r) → w.live (c+9) z ∧ w.live (c+9) r ∧
      ∀ i, c ≤ i → i < c+9 → w.channel i z r ∧ w.channel i r z)
    {n : Nat} {z r : α} (slot : assign starts n = some (z,r)) :
    w.live (n*5+5) z ∧ w.live (n*5+5) r ∧ w.channel (n*5+1) z r ∧ w.channel (n*5+1) r z := by
  obtain ⟨c,ev,rfl⟩ := (assigned seq).mp slot
  obtain ⟨hz,hr,ch⟩ := guarded c z r ev
  exact ⟨w.earlier (by omega) hz, w.earlier (by omega) hr, ch _ (by omega) (by omega)⟩

/-- Survival filters delivery, not sender decisions. Overlapping rows and
multiple relays need only one copy of each packet. -/
def collect [DecidableEq α] (alive : α → Bool) (row rev : α → List α)
    (boxes : α → List (Packet α)) (y : α) : List (Packet α) :=
  if alive y then (((y :: (row y ++ rev y)).filter alive).flatMap boxes).eraseDups
  else []

variable {rev : α → List α} {parts : List α → Prop}

/-- Concurrent introductions elsewhere cannot change even the order of the
packets read here. The cycle is a proof witness, not a mailbox filter. -/
theorem Band.collectLocal [DecidableEq α] (a : Band w E t H h row rev xs)
    (alive : α → Bool) {left right : α → List (Packet α)}
    (same : ∀ x ∈ xs, left x = right x) (y : α) (hy : y ∈ xs) :
    collect alive row rev left y = collect alive row rev right y := by
  unfold collect
  split
  · rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.eraseDups
    apply congrArg List.flatten
    apply List.map_congr_left
    intro x hx
    apply same
    have mem := (List.mem_filter.mp hx).1
    simp only [List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | f | b
    · exact hy
    · exact a.1.inside hy f
    · exact List.mem_reverse.mp (a.2.1.inside (List.mem_reverse.mpr hy) b)
  · rfl

private theorem Partition.collect_exact [DecidableEq α]
    (a : Partition w E t H h row rev parts) (q : Quiet w E t)
    (i : Nat) (hi : i < 4) (boxes : α → List (Packet α)) (y : α) (p : Packet α) :
    p ∈ collect (fun x => decide (w.live (t+i+1) x)) row rev boxes y ↔
      repeatMail w E (t+i) (fun x v => v ∈ boxes x) y p := by
  by_cases hy : w.live (t+i+1) y
  · obtain ⟨s, hs, mem⟩ := a.cover y (w.earlier (by omega) hy)
    have band := a.installed s hs
    have old : ∀ j ≤ i, ∀ x, E (t+j) x y → E t x y := by
      intro j
      induction j with
      | zero => exact fun _ _ e => e
      | succ j ih => exact fun _ x e => ih (by omega) x ((q j (by omega) x y).mp e).1
    simp only [collect, hy, decide_true, ite_true, List.mem_eraseDups, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq, List.mem_cons, List.mem_append, repeatMail, true_and]
    constructor
    · rintro ⟨x, ⟨edge, hx⟩, got⟩
      refine ⟨x, got, hx, edge.imp_right fun e => ?_⟩
      exact q.hold.untilSwitch (band.1.symm y x ((band.2.2 y mem x).mpr e)) i
        (by omega) (w.earlier (by omega) hx) (w.earlier (by omega) hy)
    · rintro ⟨x, got, hx, edge⟩
      exact ⟨x, ⟨edge.imp_right fun e => (band.2.2 y mem x).mp
        (band.1.symm x y (old i (Nat.le_refl _) x e)), hx⟩, got⟩
  · simp [collect, repeatMail, hy]

/-- Only received copies, excluding local retention. The sender chooses
its payload for each destination before the transport filters exits. -/
def incoming [DecidableEq α] {β : Type} [BEq β] (alive : α → Bool) (row rev : α → List α)
    (send : α → α → List β) (y : α) : List β :=
  if alive y then (((row y ++ rev y).eraseDups.filter alive).flatMap
    fun x => send x y).eraseDups else []

private theorem Partition.incoming_exact [DecidableEq α] {β : Type} [BEq β] [LawfulBEq β]
    (a : Partition w E t H h row rev parts) (q : Quiet w E t)
    (i : Nat) (hi : i < 4) (send : α → α → List β) (y : α) (p : β) :
    p ∈ incoming (fun x => decide (w.live (t+i+1) x)) row rev send y ↔
      w.live (t+i+1) y ∧ ∃ x, p ∈ send x y ∧ w.live (t+i+1) x ∧ E (t+i) x y := by
  by_cases hy : w.live (t+i+1) y
  · obtain ⟨s, hs, mem⟩ := a.cover y (w.earlier (by omega) hy)
    have band := a.installed s hs
    have old : ∀ j ≤ i, ∀ x, E (t+j) x y → E t x y := by
      intro j
      induction j with
      | zero => exact fun _ _ e => e
      | succ j ih => exact fun _ x e => ih (by omega) x ((q j (by omega) x y).mp e).1
    simp only [incoming, hy, decide_true, ite_true, List.mem_eraseDups, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq, List.mem_append, true_and]
    constructor
    · rintro ⟨x, ⟨edge, hx⟩, got⟩
      exact ⟨x, got, hx, q.hold.untilSwitch (band.1.symm y x ((band.2.2 y mem x).mpr edge)) i
        (by omega) (w.earlier (by omega) hx) (w.earlier (by omega) hy)⟩
    · rintro ⟨x, got, hx, edge⟩
      exact ⟨x, ⟨(band.2.2 y mem x).mp (band.1.symm x y (old i (Nat.le_refl _) x edge)), hx⟩, got⟩
  · simp [incoming, hy]

/-- Retain every direct payload. For forwarding, deduplicate only after
attaching the instruction, so distinct offsets cannot overwrite each other. -/
def slicedBoxes [DecidableEq α] (first last : α → Bool) (row rev : α → List α)
    (h k : Nat) (boxes : α → List (Packet α)) (y : α) :=
  let queue := incoming first row rev fun x z =>
    (boxes x).map fun p => (p, instruction k (row x) (rev x) z)
  let send := fun z v => (queue z).flatMap fun item =>
    match item.2 with
    | none => []
    | some (dir, j) =>
      if v ∈ repeatSlice h k j (if dir then row z else rev z) then [item.1] else []
  if last y then (collect first row rev boxes y ++
    incoming last row rev send y).eraseDups else []

theorem Partition.sliced_exact [DecidableEq α] (a : Partition w E t H h row rev parts)
    (q : Quiet w E t) (k : Nat) (boxes : α → List (Packet α))
    (protectedSrc : ∀ x, ∀ p ∈ boxes x, w.live (t+4) x) (y : α) (p : Packet α) :
    p ∈ slicedBoxes (fun x => decide (w.live (t+3) x)) (fun x => decide (w.live (t+4) x))
      row rev h k boxes y ↔ ∃ x, p ∈ boxes x ∧ slicedReceipt w E t h k row rev x y := by
  by_cases hy : w.live (t+4) y
  · simp only [slicedBoxes, hy, decide_true, ite_true, List.mem_eraseDups, List.mem_append,
      a.collect_exact q 2 (by decide), a.incoming_exact q 3 (by decide),
      List.mem_flatMap, a.incoming_exact q 2 (by decide), List.mem_map, true_and]
    constructor
    · rintro (⟨_, x, got, _, edge⟩ | ⟨z, ⟨⟨v, inst⟩, ⟨_, x, ⟨u, got, eq⟩, _, e⟩, sent⟩, hz, last⟩)
      · exact ⟨x, got, protectedSrc x p got, hy, edge.imp_right Or.inl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        cases hi : instruction k (row x) (rev x) z with
        | none => simp [hi] at sent
        | some pair =>
          obtain ⟨dir, j⟩ := pair
          by_cases mem : y ∈ repeatSlice h k j (if dir then row z else rev z)
          · simp [hi, mem] at sent
            subst p
            exact ⟨x, got, protectedSrc x u got, hy, Or.inr (Or.inr ⟨z, dir, j, e, hz, hi, mem, last⟩)⟩
          · simp [hi, mem] at sent
    · rintro ⟨x, got, hx, _, path⟩
      rcases path with self | direct | ⟨z, dir, j, e, hz, hi, mem, last⟩
      · exact Or.inl ⟨w.earlier (by omega) hy, x, got, w.earlier (by omega) hx, Or.inl self⟩
      · exact Or.inl ⟨w.earlier (by omega) hy, x, got, w.earlier (by omega) hx, Or.inr direct⟩
      · exact Or.inr ⟨z, ⟨(p, some (dir, j)), ⟨w.earlier (by omega) hz, x,
          ⟨p, got, by simp [hi]⟩, w.earlier (by omega) hx, e⟩, by simp [mem]⟩, hz, last⟩
  · simp [slicedBoxes, slicedReceipt, hy]

/-- Two projections of the same first transmission: retain all copies,
but only marked copies enter the repeat queue. Filter before deduplication. -/
def selectiveBoxes [DecidableEq α] (first last : α → Bool) (row rev : α → List α)
    (mark : α → α → Bool) (boxes : α → List (Packet α)) (y : α) :=
  let queue := incoming first row rev (fun x z => if mark x z then boxes x else [])
  if last y then (collect first row rev boxes y ++
    incoming last row rev (fun z _ => queue z) y).eraseDups else []

theorem Partition.selective_exact [DecidableEq α]
    (a : Partition w E t H h row rev parts) (q : Quiet w E t)
    (mark : α → α → Bool) (boxes : α → List (Packet α)) (y : α) (p : Packet α) :
    p ∈ selectiveBoxes (fun x => decide (w.live (t+3) x)) (fun x => decide (w.live (t+4) x))
      row rev mark boxes y ↔ flagged w E t (fun x z => mark x z) (fun x v => v ∈ boxes x) y p := by
  by_cases hy : w.live (t+4) y
  · simp only [selectiveBoxes, hy, decide_true, ite_true, List.mem_eraseDups, List.mem_append,
      a.collect_exact q 2 (by decide), a.incoming_exact q 3 (by decide),
      a.incoming_exact q 2 (by decide), flagged, true_and]
    apply or_congr_right
    constructor
    · rintro ⟨z, ⟨_, x, got, hx, edge⟩, hz, last⟩
      split at got
      · exact ⟨z, hz, last, x, got, hx, edge, by assumption⟩
      · contradiction
    · rintro ⟨z, hz, last, x, got, hx, edge, flag⟩
      exact ⟨z, ⟨w.earlier (by omega) hz, x, by simpa [flag], hx, edge⟩, hz, last⟩
  · simp [selectiveBoxes, flagged, hy]

/-- Receipt at one end of the temporary channel, tagged with the local cut. -/
noncomputable def tagged (w : Mesh.World α) (t H : Nat) (z r : α)
    (f b : List α) (x : α) : List (Packet α) :=
  if x = z ∧ w.live (t+2) z ∧ w.live (t+2) r then
    [(z, (f ++ [r]).take H, (r :: b).take H)] else []

private theorem tagged_exact (z r : α) (f b : List α) (x : α) (p : Packet α) :
    p ∈ tagged w t H z r f b x ↔ exchange w t H z r f b x p := by
  unfold tagged exchange
  split <;> simp_all

noncomputable def notices [DecidableEq α] (w : Mesh.World α) (E : Nat → α → α → Prop)
    (t H : Nat) (row rev : α → List α) (z r : α) : α → List (Packet α) :=
  let seed := fun x => tagged w t H z r (plan w E t H row r) (plan w E t H rev r) x ++
    tagged w t H r z (plan w E t H row z) (plan w E t H rev z) x
  collect (fun x => decide (w.live (t+4) x)) row rev
    (collect (fun x => decide (w.live (t+3) x)) row rev seed)

/-- A shared batch of channel receipts gives the isolated splice's exact
inbox after both broadcasts if the receipts agree on this input cycle. -/
theorem Band.sharedNotices [DecidableEq α] (a : Band w E t H h row rev xs)
    (z r : α) (batch : α → List (Packet α))
    (same : ∀ x ∈ xs, batch x =
      tagged w t H z r (plan w E t H row r) (plan w E t H rev r) x ++
      tagged w t H r z (plan w E t H row z) (plan w E t H rev z) x)
    (y : α) (hy : y ∈ xs) :
    collect (fun x => decide (w.live (t+4) x)) row rev
      (collect (fun x => decide (w.live (t+3) x)) row rev batch) y =
      notices w E t H row rev z r y :=
  a.collectLocal _ (a.collectLocal _ same) y hy

/-- The list indexes channel events in the execution. A device only sees
receipts addressed to itself, not the list of other introductions. -/
noncomputable def receipts [DecidableEq α] (w : Mesh.World α) (E : Nat → α → α → Prop)
    (t H : Nat) (row rev : α → List α) (events : List (α × α)) (x : α) :=
  events.flatMap fun (z, r) =>
    tagged w t H z r (plan w E t H row r) (plan w E t H rev r) x ++
    tagged w t H r z (plan w E t H row z) (plan w E t H rev z) x

/-- Swapping the two local rows flips the instruction bit, not the offset. -/
theorem slicedSwap [DecidableEq α] {x y : α}
    (got : slicedReceipt w E t h k rev row x y) : slicedReceipt w E t h k row rev x y := by
  obtain ⟨a, b, path⟩ := got
  refine ⟨a, b, path.imp_right (Or.imp_right ?_)⟩
  rintro ⟨z, dir, j, e, l, inst, mem, last⟩
  refine ⟨z, !dir, j, e, l, ?_, ?_, last⟩
  · by_cases f : z ∈ repeaters k (row x) <;> by_cases r : z ∈ repeaters k (rev x) <;>
      simp [instruction, f, r] at inst ⊢ <;> simp [← inst.1, inst.2]
  · cases dir <;> exact mem

noncomputable def slicedNotices [DecidableEq α] (w : Mesh.World α) (E : Nat → α → α → Prop)
    (t H h k : Nat) (row rev : α → List α) (events : List (α × α)) :=
  slicedBoxes (fun x => decide (w.live (t+3) x)) (fun x => decide (w.live (t+4) x))
    row rev h k (receipts w E t H row rev events)

private theorem protectedReceipt [DecidableEq α] {events : List (α × α)}
    (safe : ∀ e ∈ events, w.live (t+5) e.1 ∧ w.live (t+5) e.2)
    (u : α) (v : Packet α) (hv : v ∈ receipts w E t H row rev events u) : w.live (t+4) u := by
  obtain ⟨⟨s,r⟩, he, got⟩ := List.mem_flatMap.mp hv
  obtain ⟨hs,hr⟩ := safe _ he
  simp only [List.mem_append, tagged_exact, exchange] at got
  rcases got with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact w.earlier (by omega) hs
  · exact w.earlier (by omega) hr

/-- Even beyond the required horizon, restricting destinations never creates
a payload absent from the unrestricted two broadcasts on the same links. -/
theorem Partition.slicedSubset [DecidableEq α] (part : Partition w E t H h row rev parts)
    (q : Quiet w E t) {events : List (α × α)}
    (safe : ∀ e ∈ events, w.live (t+5) e.1 ∧ w.live (t+5) e.2)
    {y : α} {p : Packet α} (hp : p ∈ slicedNotices w E t H h k row rev events y) :
    p ∈ collect (fun x => decide (w.live (t+4) x)) row rev
      (collect (fun x => decide (w.live (t+3) x)) row rev (receipts w E t H row rev events)) y := by
  rw [part.collect_exact q 3 (by decide)]
  simp only [part.collect_exact q 2 (by decide)]
  obtain ⟨x, sent, hx, hy, path⟩ := (part.sliced_exact q k _ (protectedReceipt safe) y p).mp hp
  have src := w.earlier (show t+3 ≤ t+4 by omega) hx
  rcases path with self | direct | ⟨z, _, _, edge, hz, _, _, last⟩
  · exact ⟨hy, y, ⟨w.earlier (by omega) hy, x, sent, src, .inl self⟩, hy, .inl rfl⟩
  · exact ⟨hy, y, ⟨w.earlier (by omega) hy, x, sent, src, .inr direct⟩, hy, .inl rfl⟩
  · exact ⟨hy, z, ⟨w.earlier (by omega) hz, x, sent, src, .inr edge⟩, hz, .inr last⟩

/-- Protection is required only for endpoints of actual introductions.
Every seeded packet reaches the decision inbox in either reading direction. -/
theorem Partition.slicedCoverage [DecidableEq α] (part : Partition w E t H h row rev parts)
    (pos : 0 < W) (budget : w.Budget E W k) (q : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k) (events : List (α × α))
    (safe : ∀ e ∈ events, w.live (t+5) e.1 ∧ w.live (t+5) e.2)
    {z x : α} {a b : List α} (band : Band w E t H h row rev ((a ++ x :: b) ++ [z]))
    (near : a.length < H ∨ b.length < H) (dst : w.live (t+4) x)
    {p : Packet α} (sent : p ∈ receipts w E t H row rev events z) :
    p ∈ slicedNotices w E t H h k row rev events x := by
  have protectedSrc : ∀ u, ∀ v ∈ receipts w E t H row rev events u, w.live (t+4) u := by
    exact protectedReceipt safe
  refine (part.sliced_exact q k _ protectedSrc x p).mpr ⟨z, sent, ?_⟩
  have reach {f g : α → List α} (l r : List α)
      (c : CycleRows w E t H h f (z :: (l ++ x :: r)))
      (o : CycleRows w E t H h g (z :: (l ++ x :: r).reverse)) (small : l.length < H) :
      slicedReceipt w E t h k f g z x := by
    have idx : l.length < (l ++ x :: r).length := by simp
    have eq : (l ++ x :: r)[l.length] = x := by simp
    have got := c.slicedDelivery o pos budget q.hold width radius _ idx small
      (protectedSrc z p sent) (by rwa [eq])
    rwa [eq] at got
  have f := recut _ [z] band.1
  rcases near with left | right
  · exact reach a b f (by simpa using band.2.1) left
  · apply slicedSwap
    exact reach b.reverse a.reverse (by simpa using band.2.1) (by simpa using f) (by simpa)

/-- Project events for analysis only. Even repeated introductions touching
this cycle are preserved in order, not silently discarded. -/
theorem receipts_project [DecidableEq α] {xs : List α} {x : α}
    (events : List (α × α)) (hx : x ∈ xs) :
    receipts w E t H row rev events x = receipts w E t H row rev
      (events.filter fun p => decide (p.1 ∈ xs ∨ p.2 ∈ xs)) x := by
  induction events with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨z, r⟩ := p
    by_cases hit : z ∈ xs ∨ r ∈ xs
    · simp [receipts] at ih
      simp [receipts, hit, ih]
    · have hz : x ≠ z := fun e => hit (.inl (e ▸ hx))
      have hr : x ≠ r := fun e => hit (.inr (e ▸ hx))
      simpa [receipts, hit, tagged, hz, hr] using ih

private theorem Band.incomingLocal [DecidableEq α] {β : Type} [BEq β]
    (a : Band w E t H h row rev xs)
    (alive : α → Bool) {left right : α → α → List β}
    (same : ∀ x ∈ xs, ∀ y, left x y = right x y) (y : α) (hy : y ∈ xs) :
    incoming alive row rev left y = incoming alive row rev right y := by
  unfold incoming
  split
  · rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.eraseDups
    apply congrArg List.flatten
    apply List.map_congr_left
    intro x hx
    apply same
    rcases List.mem_append.mp (List.mem_eraseDups.mp (List.mem_filter.mp hx).1) with f | b
    · exact a.1.inside hy f
    · exact List.mem_reverse.mp (a.2.1.inside (List.mem_reverse.mpr hy) b)
  · rfl

/-- Restricting the event list to this cycle preserves the ordered inbox,
including copies forwarded with a destination-specific instruction. -/
theorem Band.slicedProject [DecidableEq α] (a : Band w E t H h row rev xs)
    (events : List (α × α)) (k : Nat) (y : α) (hy : y ∈ xs) :
    slicedNotices w E t H h k row rev events y = slicedNotices w E t H h k row rev
      (events.filter fun p => decide (p.1 ∈ xs ∨ p.2 ∈ xs)) y := by
  unfold slicedNotices slicedBoxes
  dsimp only
  rw [a.collectLocal _ (fun _ hx => receipts_project events hx) y hy]
  split
  · congr 2
    apply a.incomingLocal _ _ y hy
    intro z hz _
    apply congrArg (fun queue => List.flatMap _ queue)
    apply a.incomingLocal _ _ z hz
    intro x hx _
    rw [receipts_project events hx]
  · rfl

/-- Other cycles cannot change even the order of retained or repeated copies. -/
theorem Band.selectiveLocal [DecidableEq α] (a : Band w E t H h row rev xs)
    (first last : α → Bool) (mark : α → α → Bool) {left right : α → List (Packet α)}
    (same : ∀ x ∈ xs, left x = right x) (y : α) (hy : y ∈ xs) :
    selectiveBoxes first last row rev mark left y = selectiveBoxes first last row rev mark right y := by
  unfold selectiveBoxes
  dsimp only
  rw [a.collectLocal first same y hy]
  split
  · congr 2
    apply a.incomingLocal last _ y hy
    intro z hz _
    apply a.incomingLocal first _ z hz
    intro x hx _
    rw [same x hx]
  · rfl

noncomputable def selectiveNotices [DecidableEq α] (w : Mesh.World α) (E : Nat → α → α → Prop)
    (t H k : Nat) (row rev : α → List α) (events : List (α × α)) :=
  selectiveBoxes (fun x => decide (w.live (t+3) x)) (fun x => decide (w.live (t+4) x))
    row rev (fun x z => decide (z ∈ repeaters k (row x) ∨ z ∈ repeaters k (rev x)))
    (receipts w E t H row rev events)

/-- Compute both ordered plans from one shared batch. Only the two input
cycles must each see this introduction alone; other cycles can merge too. -/
theorem Partition.selectivePlans [DecidableEq α] (part : Partition w E t H h row rev parts)
    {u v : List α} {z r : α} (a : Band w E t H h row rev (u ++ [z]))
    (b : Band w E t H h row rev (v ++ [r])) (nd : ((u ++ [z]) ++ (v ++ [r])).Nodup)
    (pos : 0 < W) (budget : w.Budget E W k) (q : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (src : w.live (t+5) z) (other : w.live (t+5) r)
    (events : List (α × α))
    (one : ∀ s ∈ [u ++ [z], v ++ [r]],
      (events.filter fun p => decide (p.1 ∈ s ∨ p.2 ∈ s)) = [(z,r)]) :
    let mail := selectiveNotices w E t H k row rev events
    Plans H ((u ++ [z]) ++ (v ++ [r])) (fun x => decide (w.live (t+4) x))
      (fun x => readMail H false x (plan w E t H row x) (mail x))
      (fun x => readMail H true x (plan w E t H rev x) (mail x)) := by
  have links : ∀ y ∈ (u ++ [z]) ++ (v ++ [r]), ∀ x, E t y x ↔ x ∈ row y ∨ x ∈ rev y := by
    intro y hy
    exact (List.mem_append.mp hy).elim (a.2.2 y) (b.2.2 y)
  have single := selectiveMerged a.1 a.2.1 b.1 b.2.1 links nd pos budget q width radius src other
    (alive := fun x => decide (w.live (t+4) x)) (fun _ hx => of_decide_eq_true hx)
    (selectiveNotices w E t H k row rev [(z,r)]) (by
      intro y p
      unfold selectiveNotices
      rw [part.selective_exact q]
      simp only [receipts, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
        tagged_exact, decide_eq_true_eq]
      rfl)
  intro mail pre x post cut live
  have hx : x ∈ (u ++ [z]) ++ (v ++ [r]) := by rw [cut]; simp
  have project (s : List α) (hs : s ∈ [u ++ [z], v ++ [r]]) (c : Band w E t H h row rev s)
      (mem : x ∈ s) : mail x = selectiveNotices w E t H k row rev [(z,r)] x := by
    apply c.selectiveLocal _ _ _ _ x mem
    intro y hy
    rw [receipts_project events hy, one s hs]
  have same := (List.mem_append.mp hx).elim (project _ (by simp) a) (project _ (by simp) b)
  dsimp only
  rw [same]
  exact single pre x post cut live

/-- A single event on this network suffices for the isolated mailbox
calculation, irrespective of how many other networks merge concurrently. -/
theorem Band.concurrentNotices [DecidableEq α] (a : Band w E t H h row rev xs)
    (events : List (α × α)) (z r : α)
    (one : (events.filter fun p => decide (p.1 ∈ xs ∨ p.2 ∈ xs)) = [(z, r)])
    (y : α) (hy : y ∈ xs) :
    collect (fun x => decide (w.live (t+4) x)) row rev
      (collect (fun x => decide (w.live (t+3) x)) row rev
        (receipts w E t H row rev events)) y = notices w E t H row rev z r y := by
  apply a.sharedNotices z r _ _ y hy
  intro x hx
  rw [receipts_project events hx, one]
  simp [receipts]

/-- Distinct events use disjoint networks, measured by prior obligations,
not by the identities of the two people opening each channel. -/
def independent (rel : α → α → Prop) (p q : α × α) : Prop :=
  ∀ x ∈ [p.1, p.2], ∀ y ∈ [q.1, q.2], ¬rel x y

/-- Even an event involving the second endpoint of a channel is isolated.
Pairwise separation counts occurrences, so duplicates cannot slip through. -/
theorem isolatedEvent [DecidableEq α] {xs : List α}
    {rel : α → α → Prop}
    (joined : ∀ x ∈ xs, ∀ y ∈ xs, rel x y)
    {events : List (α × α)} (sep : events.Pairwise (independent rel))
    {p : α × α} (event : p ∈ events) (hit : p.1 ∈ xs ∨ p.2 ∈ xs) :
    (events.filter fun q => decide (q.1 ∈ xs ∨ q.2 ∈ xs)) = [p] := by
  let test := fun q : α × α => decide (q.1 ∈ xs ∨ q.2 ∈ xs)
  have pick : ∀ q, test q = true → ∃ x ∈ [q.1, q.2], x ∈ xs := by
    intro q hq
    rcases of_decide_eq_true hq with hq | hq
    · exact ⟨_, by simp, hq⟩
    · exact ⟨_, by simp, hq⟩
  have mem : p ∈ events.filter test := List.mem_filter.mpr ⟨event, decide_eq_true hit⟩
  have pair := sep.filter test
  have all : ∀ q ∈ events.filter test, test q = true := fun _ hq => (List.mem_filter.mp hq).2
  change events.filter test = [p]
  generalize events.filter test = l at mem pair all ⊢
  match l with
  | [] => simp at mem
  | [q] => simp_all only [List.mem_singleton]
  | q :: r :: rest =>
    obtain ⟨x, hx, xsx⟩ := pick q (all q (by simp))
    obtain ⟨y, hy, xsy⟩ := pick r (all r (by simp))
    exact False.elim ((List.pairwise_cons.mp pair).1 r (by simp) x hx y hy (joined x xsx y xsy))

/-- Count sender-packet pairs, so identical payloads from different relays
still cost separate transmissions. The bound covers even the entire source
cycle's queues before any repeat-round exits, not just one reader's links. -/
theorem Partition.repeatPeak [DecidableEq α] (part : Partition w E t H h row rev parts)
    {rel : α → α → Prop}
    (history : ∀ x y, w.live t x → w.live t y → (together parts x y ↔ rel x y))
    {events : List (α × α)} (sep : events.Pairwise (independent rel))
    (valid : ∀ z r, (z,r) ∈ events → ¬rel z r)
    (cycle : parts xs) (first : α → Bool) (k : Nat)
    (copies : List (α × Packet α)) (unique : copies.Nodup)
    (queued : ∀ y p, (y,p) ∈ copies → y ∈ xs ∧ p ∈ incoming first row rev
      (fun x z => if selected k row rev x z then receipts w E t H row rev events x else []) y) :
    copies.length ≤ 2*(4*k+1) ∧
      ∀ x p q, (x,p) ∈ copies → (x,q) ∈ copies → p = q := by
  have a := part.installed xs cycle
  have joined := fun x hx y hy => (history x y (a.1.live x hx) (a.1.live y hy)).mp ⟨xs,cycle,hx,hy⟩
  have origin : ∀ y p, (y,p) ∈ copies → ∃ x ∈ xs, selected k row rev x y ∧
      p ∈ receipts w E t H row rev events x := by
    intro y p hp
    obtain ⟨hy, got⟩ := queued y p hp
    unfold incoming at got
    split at got <;> simp at got
    obtain ⟨x, ⟨hx,_⟩, sent⟩ := got
    refine ⟨x, ?_, sent⟩
    rcases hx with f | b
    · exact a.1.inside hy f
    · exact List.mem_reverse.mp (a.2.1.inside (List.mem_reverse.mpr hy) b)
  by_cases hit : ∃ e ∈ events, e.1 ∈ xs ∨ e.2 ∈ xs
  · obtain ⟨⟨z,r⟩, ev, side⟩ := hit
    have one := isolatedEvent joined sep ev side
    let pivot := if z ∈ xs then z else r
    let other := if z ∈ xs then r else z
    let packet : Packet α := (pivot, (plan w E t H row other ++ [other]).take H,
      (other :: plan w E t H rev other).take H)
    let marks := repeaters k (row pivot) ++ repeaters k (rev pivot)
    have sub : copies ⊆ marks.map (fun y => (y,packet)) := by
      rintro ⟨y,p⟩ hp
      obtain ⟨x,hx,mark,got⟩ := origin y p hp
      rw [receipts_project events hx, one] at got
      simp only [receipts, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, tagged_exact, exchange] at got
      apply List.mem_map.mpr
      rcases got with ⟨rfl,_,_,rfl⟩ | ⟨rfl,_,_,rfl⟩
      · exact ⟨y, by simpa [marks,pivot,hx,selected] using mark, by simp [packet,pivot,other,hx]⟩
      · have no : z ∉ xs := fun hz => valid _ _ ev (joined _ hz _ hx)
        exact ⟨y, by simpa [marks,pivot,no,selected] using mark, by simp [packet,pivot,other,no]⟩
    have bound := unique.length_le_of_subset sub
    simp only [List.length_map, marks, List.length_append, repeaters, List.length_take] at bound
    refine ⟨by omega, ?_⟩
    intro x p q hp hq
    obtain ⟨_,_,ep⟩ := List.mem_map.mp (sub hp)
    obtain ⟨_,_,eq⟩ := List.mem_map.mp (sub hq)
    exact (Prod.mk.inj ep).2.symm.trans (Prod.mk.inj eq).2
  · have empty : copies = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨y,p⟩ hp
      obtain ⟨x,hx,_,got⟩ := origin y p hp
      rw [receipts_project events hx, List.filter_eq_nil_iff.mpr (by
        intro e he
        simp [show ¬(e.1 ∈ xs ∨ e.2 ∈ xs) from fun h => hit ⟨e,he,h⟩])] at got
      simp [receipts] at got
    simp [empty]

private theorem erasedUnique [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  have loop : ∀ s acc : List α, acc.Nodup →
      (List.eraseDupsBy.loop (fun x y => x == y) s acc).Nodup := by
    intro s
    induction s with
    | nil => exact fun acc nd => (List.reverse_perm acc).symm.nodup nd
    | cons x s ih =>
      intro acc nd
      rw [List.eraseDupsBy.loop.eq_2]
      split
      · exact ih acc nd
      · apply ih
        have no := ‹acc.any (fun y => x == y) = false›
        simp at no
        exact List.nodup_cons.mpr ⟨fun hx => no x hx rfl, nd⟩
  exact loop l [] (by simp)

/-- Count the actual instructed queue, including notices with no forwarding duty.
A single event can seed only one endpoint in the relay's cycle. -/
theorem Partition.instructionPeak [DecidableEq α] (part : Partition w E t H h row rev parts)
    {rel : α → α → Prop}
    (history : ∀ x y, w.live t x → w.live t y → (together parts x y ↔ rel x y))
    {events : List (α × α)} (sep : events.Pairwise (independent rel))
    (valid : ∀ z r, (z,r) ∈ events → ¬rel z r)
    (first : α → Bool) (k : Nat) (y : α) (hy : w.live t y) :
    (incoming first row rev (fun x z => (receipts w E t H row rev events x).map
      fun p => (p, instruction k (row x) (rev x) z)) y).length ≤ 1 := by
  obtain ⟨s,hs,mem⟩ := part.cover y hy
  have a := part.installed s hs
  have joined := fun x hx z hz => (history x z (a.1.live x hx) (a.1.live z hz)).mp ⟨s,hs,hx,hz⟩
  unfold incoming
  split
  case isFalse => simp
  by_cases hit : ∃ e ∈ events, e.1 ∈ s ∨ e.2 ∈ s
  · obtain ⟨⟨z,r⟩,ev,side⟩ := hit
    have one := isolatedEvent joined sep ev side
    let pivot := if z ∈ s then z else r
    let other := if z ∈ s then r else z
    let packet : Packet α := (pivot, (plan w E t H row other ++ [other]).take H,
      (other :: plan w E t H rev other).take H)
    apply Nat.le_trans ((erasedUnique _).length_le_of_subset (l₂ :=
      [(packet, instruction k (row pivot) (rev pivot) y)]) ?_) (by simp)
    intro item hi
    obtain ⟨x,edge,sent⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hi)
    have hx : x ∈ s := by
      rcases List.mem_append.mp (List.mem_eraseDups.mp (List.mem_filter.mp edge).1) with f | b
      · exact a.1.inside mem f
      · exact List.mem_reverse.mp (a.2.1.inside (List.mem_reverse.mpr mem) b)
    obtain ⟨p,got,rfl⟩ := List.mem_map.mp sent
    rw [receipts_project events hx, one] at got
    simp only [receipts, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append, tagged_exact, exchange] at got
    rcases got with ⟨rfl,_,_,rfl⟩ | ⟨rfl,_,_,rfl⟩
    · simp [packet,pivot,other,hx]
    · have no : z ∉ s := fun hz => valid _ _ ev (joined _ hz _ hx)
      simp [packet,pivot,other,no]
  · apply Nat.le_trans ((erasedUnique _).length_le_of_subset (l₂ := []) ?_) (by simp)
    intro item hi
    obtain ⟨x,edge,sent⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hi)
    have hx : x ∈ s := by
      rcases List.mem_append.mp (List.mem_eraseDups.mp (List.mem_filter.mp edge).1) with f | b
      · exact a.1.inside mem f
      · exact List.mem_reverse.mp (a.2.1.inside (List.mem_reverse.mpr mem) b)
    obtain ⟨p,got,_⟩ := List.mem_map.mp sent
    rw [receipts_project events hx, List.filter_eq_nil_iff.mpr (by
      intro e he
      simp [show ¬(e.1 ∈ s ∨ e.2 ∈ s) from fun h => hit ⟨e,he,h⟩])] at got
    simp [receipts] at got

/-- Count distinct pre-exit channels before delivery or inbox deduplication. -/
theorem slicedOutgoing [DecidableEq α] (peers f b : List α) (h k : Nat)
    (queue : List (Packet α × Option (Bool × Nat))) (nd : peers.Nodup)
    (one : queue.length ≤ 1) :
    (peers.flatMap fun v => queue.flatMap fun item =>
      match item.2 with
      | none => []
      | some (dir,j) => if v ∈ repeatSlice h k j (if dir then f else b)
          then [item.1] else []).length ≤ 10*k := by
  match queue with
  | [] => clear nd; induction peers <;> simp_all [-List.length_flatMap]
  | (_,none) :: l =>
    have : l = [] := by simpa using one
    subst l
    clear nd
    induction peers <;> simp_all [-List.length_flatMap]
  | (p,some (dir,j)) :: l =>
    have : l = [] := by simpa using one
    subst l
    let targets := repeatSlice h k j (if dir then f else b)
    let test := fun x => decide (x ∈ targets)
    have sub : peers.filter test ⊆ targets := fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
    have bound : (peers.filter test).length ≤ 10*k := Nat.le_trans
      (List.Nodup.length_le_of_subset (List.Pairwise.filter test nd) sub) (repeatSlice_length h k j _)
    refine Nat.le_trans ?_ bound
    clear bound
    clear sub nd
    induction peers with
    | nil => simp
    | cons x xs ih =>
      by_cases hx : x ∈ targets <;> simp [test, targets] at hx ih ⊢ <;> simp [hx] <;> omega

/-- Label every queued transmission before merging identical payloads at the reader. -/
def attempts (peers : List α) (queue : α → List (Packet α)) :=
  peers.flatMap fun x => (queue x).map (Prod.mk x)

private theorem attemptsUnique (peers : List α) (queue : α → List (Packet α))
    (nd : peers.Nodup) (once : ∀ x, (queue x).Nodup) : (attempts peers queue).Nodup := by
  unfold attempts
  induction peers with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.nodup_append]
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    refine ⟨List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (congrArg Prod.snd eq))
      (once x)), ih rest, ?_⟩
    simp only [List.mem_map, List.mem_flatMap]
    rintro _ ⟨p,_,rfl⟩ _ ⟨y,hy,r,_,rfl⟩ eq
    have same : x = y := congrArg Prod.fst eq
    exact fresh (same.symm ▸ hy)

private theorem rowCap [DecidableEq α] (c : CycleRows w E t H h row xs)
    {x : α} (mem : x ∈ xs) : (row x).length ≤ H ∧ x ∉ row x := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  obtain ⟨b,_,lim,eq⟩ := c.cover i hi
  rw [eq]
  refine ⟨Nat.le_trans (List.length_take_le ..) lim, ?_⟩
  intro hx
  have view := foundingView xs c.unique i hi
  have bad := List.mem_of_mem_take hx
  rw [← view.1] at bad
  exact ((view.2 _).mp bad).2 rfl

/-- At the start of the repeat round, count even links about to lose an endpoint.
The same peer in both directions represents only one ordinary channel. -/
theorem Partition.attemptPeak [DecidableEq α] (part : Partition w E t H h row rev parts)
    {rel : α → α → Prop}
    (history : ∀ x y, w.live t x → w.live t y → (together parts x y ↔ rel x y))
    {events : List (α × α)} (sep : events.Pairwise (independent rel))
    (valid : ∀ z r, (z,r) ∈ events → ¬rel z r)
    (q : Quiet w E t) (k : Nat) (y : α) (hy : w.live (t+3) y) :
    let alive := fun x => decide (w.live (t+3) x)
    let peers := (row y ++ rev y).eraseDups.filter alive
    let queue := incoming alive row rev (fun x z => if selected k row rev x z then
      receipts w E t H row rev events x else [])
    (∀ x, x ∈ peers ↔ E (t+3) x y) ∧ peers.length ≤ 2*H ∧
      (queue y).length ≤ 1 ∧ (queue y).length + (attempts peers queue).length ≤ 2*(4*k+1) := by
  intro alive peers queue
  obtain ⟨s, hs, mem⟩ := part.cover y (w.earlier (by omega) hy)
  have band := part.installed s hs
  constructor
  · intro x
    simp only [peers, alive, List.mem_filter, List.mem_eraseDups, List.mem_append,
      decide_eq_true_eq, ← band.2.2 y mem x]
    constructor
    · exact fun ⟨e,hx⟩ => q.hold.untilSwitch (band.1.symm y x e) 3 (by decide) hx hy
    · intro e
      obtain ⟨e,hx,_⟩ := (q 2 (by decide) x y).mp e
      have old := ((q 0 (by decide) x y).mp ((q 1 (by decide) x y).mp e).1).1
      exact ⟨band.1.symm x y old,hx⟩
  · obtain ⟨f,nf⟩ := rowCap band.1 mem
    obtain ⟨b,nb⟩ := rowCap band.2.1 (List.mem_reverse.mpr mem)
    have nd : peers.Nodup := List.Pairwise.filter alive (erasedUnique _)
    have sub : peers ⊆ row y ++ rev y := fun _ h => List.mem_eraseDups.mp (List.mem_filter.mp h).1
    have fresh : y ∉ peers := fun h => (List.mem_append.mp (sub h)).elim nf nb
    have once : ∀ x, (queue x).Nodup := by
      intro x
      unfold queue incoming
      split
      · exact erasedUnique (α := Packet α) _
      · simp
    have bound := nd.length_le_of_subset sub
    rw [List.length_append] at bound
    refine ⟨by omega, ?_⟩
    have unique := attemptsUnique (y :: peers) queue (List.nodup_cons.mpr ⟨fresh,nd⟩) once
    have both := part.repeatPeak history sep valid hs alive k _ unique (by
      intro x p hp
      simp only [attempts, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hp
      obtain ⟨z,hz,r,hr,rfl,rfl⟩ := hp
      refine ⟨?_, hr⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact mem
      rcases List.mem_append.mp (sub hz) with f | b
      · exact band.1.inside mem f
      · exact List.mem_reverse.mp (band.2.1.inside (List.mem_reverse.mpr mem) b))
    refine ⟨?_, by simpa only [attempts,List.flatMap_cons,List.length_append,List.length_map] using both.1⟩
    have incl : ∀ p ∈ queue y, (y,p) ∈ attempts (y :: peers) queue := by
      intro p hp
      exact List.mem_flatMap.mpr ⟨y,by simp,List.mem_map.mpr ⟨p,hp,rfl⟩⟩
    cases e : queue y with
    | nil => simp
    | cons p ps =>
      have small : queue y ⊆ [p] := by
        intro r hr
        exact List.mem_singleton.mpr (both.2 y r p (incl _ hr) (incl _ (by simp [e])))
      rw [← e]
      exact (once y).length_le_of_subset small

/-- Project the shared two-round inbox using the relation carried from
previous merges, without assuming an isolated initial mailbox. -/
theorem Partition.eventNotices [DecidableEq α] (part : Partition w E t H h row rev parts)
    {rel : α → α → Prop}
    (history : ∀ x y, w.live t x → w.live t y → (together parts x y ↔ rel x y))
    {events : List (α × α)} (sep : events.Pairwise (independent rel))
    {z r : α} (event : (z,r) ∈ events) (cycle : parts xs) (hit : z ∈ xs ∨ r ∈ xs)
    (y : α) (hy : y ∈ xs) :
    collect (fun x => decide (w.live (t+4) x)) row rev
      (collect (fun x => decide (w.live (t+3) x)) row rev
        (receipts w E t H row rev events)) y = notices w E t H row rev z r y := by
  have a := part.installed xs cycle
  apply a.concurrentNotices events z r _ y hy
  apply isolatedEvent _ sep event hit
  intro x hx u hu
  exact (history x u (a.1.live x hx) (a.1.live u hu)).mp ⟨xs, cycle, hx, hu⟩

/-- Construct the finite mailbox for a merge step from installed rows,
without enumerating the network or choosing a successful relay. -/
theorem Partition.notices_exact [DecidableEq α]
    (a : Partition w E t H h row rev parts) (q : Quiet w E t) (z r y : α) (p : Packet α) :
    p ∈ notices w E t H row rev z r y ↔
      repeatMail w E (t+3) (repeatMail w E (t+2) (fun x v =>
        exchange w t H z r (plan w E t H row r) (plan w E t H rev r) x v ∨
        exchange w t H r z (plan w E t H row z) (plan w E t H rev z) x v)) y p := by
  unfold notices
  rw [a.collect_exact q 3 (by decide)]
  simp only [a.collect_exact q 2 (by decide), List.mem_append, tagged_exact]

/-- Destination slicing may remove copies outside the insertion range. It
preserves both ordered plans, even with other introductions in the batch. -/
theorem Partition.slicedPlans [DecidableEq α] (part : Partition w E t H h row rev parts)
    {u v : List α} {z r : α} (a : Band w E t H h row rev (u ++ [z]))
    (b : Band w E t H h row rev (v ++ [r])) (nd : ((u ++ [z]) ++ (v ++ [r])).Nodup)
    (pos : 0 < W) (budget : w.Budget E W k) (q : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k)
    (events : List (α × α)) (safe : ∀ e ∈ events, w.live (t+5) e.1 ∧ w.live (t+5) e.2)
    (event : (z,r) ∈ events)
    (one : ∀ s ∈ [u ++ [z], v ++ [r]],
      (events.filter fun p => decide (p.1 ∈ s ∨ p.2 ∈ s)) = [(z,r)]) :
    let mail := slicedNotices w E t H h k row rev events
    Plans H ((u ++ [z]) ++ (v ++ [r])) (fun x => decide (w.live (t+4) x))
      (fun x => readMail H false x (plan w E t H row x) (mail x))
      (fun x => readMail H true x (plan w E t H rev x) (mail x)) := by
  intro mail
  let send := fun x y => exchange w t H x y (plan w E t H row y) (plan w E t H rev y)
  have side {s peers : List α} {x y : α}
      (c : Band w E t H h row rev (s ++ [x])) (d : Band w E t H h row rev (peers ++ [y]))
      (hs : s ++ [x] ∈ [u ++ [z], v ++ [r]]) (apart : y ∉ s ++ [x])
      (order : (x,y) = (z,r) ∨ (y,x) = (z,r)) :
      SegmentPlans H (s ++ [x]) (peers ++ [y]) (fun i => decide (w.live (t+4) i))
        (fun i => readMail H false i (plan w E t H row i) (mail i))
        (fun i => readMail H true i (plan w E t H rev i) (mail i)) := by
    have lx : w.live (t+5) x ∧ w.live (t+5) y := by
      rcases order with e | e <;> cases e
      · exact safe _ event
      · exact (safe _ event).symm
    have live : w.live (t+1) y := w.earlier (by omega) lx.2
    have cf : CycleRows w E t H h row (y :: peers) := recut peers [y] d.1
    have cb : CycleRows w E t H h rev (y :: peers.reverse) := by simpa using d.2.1
    have fw := front [y] peers H H H (by omega) (by omega)
    have bw := front peers.reverse [y] H H H (by omega) (by omega)
    have single : [y].take H = [y] := List.take_of_length_le (by simp; omega)
    simp only [single, List.cons_append, List.nil_append] at fw bw
    let msg : Packet α := (x, (peers ++ [y]).take H, (peers ++ [y]).reverse.take H)
    have payload : (x, (plan w E t H row y ++ [y]).take H, (y :: plan w E t H rev y).take H) = msg := by
      unfold msg
      rw [cf.planned pos budget width radius live, cb.planned pos budget width radius live]
      simp only [fw, bw, List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
    have sent : msg ∈ receipts w E t H row rev events x := by
      apply List.mem_flatMap.mpr
      refine ⟨(z,r), event, ?_⟩
      have seed : send x y x msg := ⟨rfl, w.earlier (by omega) lx.1, w.earlier (by omega) lx.2, payload.symm⟩
      rcases order with e | e <;> cases e <;> simp only [List.mem_append, tagged_exact]
      · exact .inl seed
      · exact .inr seed
    have upper (j : α) (hj : j ∈ s ++ [x]) (p : Packet α) (hp : p ∈ mail j) : p = msg := by
      have full := part.slicedSubset q safe hp
      rw [c.concurrentNotices events z r (one _ hs) j hj, part.notices_exact q] at full
      have got : repeatMail w E (t+3) (repeatMail w E (t+2) (fun i v =>
          send x y i v ∨ send y x i v)) j p := by
        rcases order with e | e <;> cases e
        · exact full
        · conv => arg 4; arg 4; ext i v; rw [or_comm]
          exact full
      have only := (isolated q (c.1.closed c.2.1 c.2.2) (send x y) (send y x)
        (fun i hi _ e => apart (e.1 ▸ hi)) j hj p).mp got
      obtain ⟨_, _, ⟨_, _, ⟨_, _, _, eq⟩, _⟩, _⟩ := only
      exact eq.trans payload
    refine segmentMail _ (c.1.frozenPlans c.2.1 pos budget width radius
      (fun i hi => w.earlier (by omega) (of_decide_eq_true hi))) ?_ mail ?_ ?_ ?_
    · intro hx
      exact (List.nodup_append.mp c.1.unique).2.2 x hx x (by simp) rfl
    · intro j hj _ p hp; rw [upper j hj p hp]
    · intro p
      refine ⟨upper x (by simp) p, ?_⟩
      rintro rfl
      have keep := w.earlier (show t+4 ≤ t+5 by omega) lx.1
      exact (part.sliced_exact q k _ (protectedReceipt safe) x msg).mpr
        ⟨x, sent, keep, keep, .inl rfl⟩
    · intro l j m cut hj near p
      subst s
      refine ⟨upper j (by simp) p, ?_⟩
      rintro rfl
      exact part.slicedCoverage pos budget q width radius events safe c near.symm
        (of_decide_eq_true hj) sent
  have sep := (List.nodup_append.mp nd).2.2
  exact joinPlans (side a b (by simp) (fun hr => sep r hr r (by simp) rfl) (.inl rfl))
    (side b a (by simp) (fun hz => sep z (by simp) z hz rfl) (.inr rfl))

/-- Both sides of an introduction compute the same spliced order from
shared broadcasts, including readers about to leave on the switch. -/
theorem Partition.eventPlans [DecidableEq α] (part : Partition w E t H h row rev parts)
    {rel : α → α → Prop}
    (history : ∀ x y, w.live t x → w.live t y → (together parts x y ↔ rel x y))
    {events : List (α × α)} (sep : events.Pairwise (independent rel))
    {z r : α} (event : (z,r) ∈ events) (diff : ¬rel z r)
    (src : w.live (t+5) z) (other : w.live (t+5) r)
    (pos : 0 < W) (budget : w.Budget E W k) (q : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k) :
    let mail := collect (fun x => decide (w.live (t+4) x)) row rev
      (collect (fun x => decide (w.live (t+3) x)) row rev (receipts w E t H row rev events))
    ∃ u v : List α, Band w E t H h row rev (u ++ [z]) ∧ Band w E t H h row rev (v ++ [r]) ∧
      ((u ++ [z]) ++ (v ++ [r])).Nodup ∧
      (∀ x, x ∈ (u ++ [z]) ++ (v ++ [r]) ↔ w.live t x ∧ (rel x z ∨ rel x r)) ∧
      (∀ s ∈ [u ++ [z], v ++ [r]],
        (events.filter fun p => decide (p.1 ∈ s ∨ p.2 ∈ s)) = [(z,r)]) ∧
      Plans H ((u ++ [z]) ++ (v ++ [r])) (fun x => decide (w.live (t+4) x))
        (fun x => readMail H false x (plan w E t H row x) (mail x))
        (fun x => readMail H true x (plan w E t H rev x) (mail x)) := by
  intro mail
  have hz := w.earlier (show t ≤ t+5 by omega) src
  have hr := w.earlier (show t ≤ t+5 by omega) other
  obtain ⟨a, ha, za⟩ := part.cover z hz
  obtain ⟨c, hc, rc⟩ := part.cover r hr
  obtain ⟨u, au, left⟩ := atIntroducer (part.installed a ha) za
  obtain ⟨v, cv, right⟩ := atIntroducer (part.installed c hc) rc
  have nd : ((u ++ [z]) ++ (v ++ [r])).Nodup := by
    refine List.nodup_append.mpr ⟨au.1.unique, cv.1.unique, ?_⟩
    rintro x hx y hy rfl
    have eq := part.separate a ha c hc x ((left x).mp hx) ((right x).mp hy)
    exact diff ((history z r hz hr).mp ⟨a, ha, za, eq.symm ▸ rc⟩)
  have side (s : List α) (hs : parts s) (p : α) (hp : p ∈ s) (x : α) :
      x ∈ s ↔ w.live t x ∧ rel x p := by
    have live := (part.installed s hs).1.live
    constructor
    · intro hx
      exact ⟨live x hx, (history x p (live x hx) (live p hp)).mp ⟨s, hs, hx, hp⟩⟩
    · rintro ⟨hx, hxp⟩
      obtain ⟨l, hl, xl, pl⟩ := (history x p hx (live p hp)).mpr hxp
      exact part.separate l hl s hs p pl hp ▸ xl
  refine ⟨u, v, au, cv, nd, ?_, ?_, ?_⟩
  · intro x
    rw [List.mem_append, left, right, side a ha z za, side c hc r rc, and_or_left]
  · intro s hs
    have original : ∃ l, parts l ∧ (∀ x, x ∈ s ↔ x ∈ l) ∧ (z ∈ s ∨ r ∈ s) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨a, ha, left, .inl (by simp)⟩
      · exact ⟨c, hc, right, .inr (by simp)⟩
    obtain ⟨l, hl, rotate, hit⟩ := original
    apply isolatedEvent _ sep event hit
    intro x hx y hy
    have live := (part.installed l hl).1.live
    have xl := (rotate x).mp hx
    have yl := (rotate y).mp hy
    exact (history x y (live x xl) (live y yl)).mp ⟨l, hl, xl, yl⟩
  have links : ∀ y ∈ (u ++ [z]) ++ (v ++ [r]), ∀ x, E t y x ↔ x ∈ row y ∨ x ∈ rev y := by
    intro y hy
    exact (List.mem_append.mp hy).elim (au.2.2 y) (cv.2.2 y)
  have single := mergedPlans au.1 au.2.1 cv.1 cv.2.1 links nd pos budget q width radius src other
    (alive := fun x => decide (w.live (t+4) x)) (fun _ hx => of_decide_eq_true hx)
    _ (part.notices_exact q z r)
  intro pre x post cut live
  have hx : x ∈ (u ++ [z]) ++ (v ++ [r]) := by rw [cut]; simp
  have same : mail x = notices w E t H row rev z r x := by
    rcases List.mem_append.mp hx with hx | hx
    · exact part.eventNotices history sep event ha (.inl za) x ((left x).mp hx)
    · exact part.eventNotices history sep event hc (.inr rc) x ((right x).mp hx)
  simpa only [same] using (show readMail H false x (plan w E t H row x) (notices w E t H row rev z r x) = _ ∧
    readMail H true x (plan w E t H rev x) (notices w E t H row rev z r x) = _ from single pre x post cut live)

theorem Band.untouched [DecidableEq α] {s : List α} (a : Band w E t H h row rev s)
    {events : List (α × α)} (hit : ¬∃ p ∈ events, p.1 ∈ s ∨ p.2 ∈ s) :
    ∀ y ∈ s, collect (fun x => decide (w.live (t+4) x)) row rev
      (collect (fun x => decide (w.live (t+3) x)) row rev (receipts w E t H row rev events)) y = [] := by
  have none : ∀ y ∈ s, receipts w E t H row rev events y = [] := by
    intro y hy
    rw [receipts_project events hy, List.filter_eq_nil_iff.mpr]
    · rfl
    intro p hp
    simp only [decide_eq_true_eq]
    exact fun h => hit ⟨p,hp,h⟩
  have silent (alive : α → Bool) (boxes : α → List (Packet α)) (empty : ∀ y ∈ s, boxes y = []) :
      ∀ y ∈ s, collect alive row rev boxes y = [] := by
    intro y hy
    rw [a.collectLocal alive (right := fun _ => []) empty y hy]
    have flat (l : List α) : l.flatMap (fun _ => ([] : List (Packet α))) = [] := by
      induction l <;> simp_all only [List.flatMap_nil, List.flatMap_cons, List.nil_append]
    simp [collect, flat]
  exact silent _ _ (silent _ _ none)

/-- Selective repeats need not reproduce the full inbox. They preserve both
ordered decisions on every network before the switch, even for a caller
that will leave during that transition. -/
theorem Partition.selectiveDecisions [DecidableEq α] (part : Partition w E t H h row rev parts)
    (sliced : Bool)
    {rel : α → α → Prop}
    (history : ∀ x y, w.live t x → w.live t y → (together parts x y ↔ rel x y))
    {events : List (α × α)} (sep : events.Pairwise (independent rel))
    (valid : ∀ z r, (z,r) ∈ events → ¬rel z r ∧ w.live (t+5) z ∧ w.live (t+5) r)
    (pos : 0 < W) (budget : w.Budget E W k) (q : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k) :
    let full := collect (fun x => decide (w.live (t+4) x)) row rev
      (collect (fun x => decide (w.live (t+3) x)) row rev (receipts w E t H row rev events))
    let small := if sliced then slicedNotices w E t H h k row rev events
      else selectiveNotices w E t H k row rev events
    ∀ x, w.live (t+4) x →
      readMail H false x (plan w E t H row x) (small x) = readMail H false x (plan w E t H row x) (full x) ∧
      readMail H true x (plan w E t H rev x) (small x) = readMail H true x (plan w E t H rev x) (full x) := by
  intro full small x hx
  have safe : ∀ e ∈ events, w.live (t+5) e.1 ∧ w.live (t+5) e.2 :=
    fun e he => (valid _ _ he).2
  have live := w.earlier (show t ≤ t+4 by omega) hx
  obtain ⟨s, hs, mem⟩ := part.cover x live
  have a := part.installed s hs
  by_cases hit : ∃ p ∈ events, p.1 ∈ s ∨ p.2 ∈ s
  · obtain ⟨⟨z,r⟩, ev, side⟩ := hit
    obtain ⟨diff, hz, hr⟩ := valid z r ev
    obtain ⟨u,v,b,c,nd,cover,one,plans⟩ := part.eventPlans history sep ev diff hz hr pos budget q width radius
    have same := fun y hy => (history x y live (a.1.live y hy)).mp ⟨s,hs,mem,hy⟩
    obtain ⟨l,d,cut⟩ := List.append_of_mem ((cover x).mpr ⟨live, side.imp (same z) (same r)⟩)
    have f := plans l x d cut (decide_eq_true hx)
    have plansSmall : Plans H ((u ++ [z]) ++ (v ++ [r])) (fun i => decide (w.live (t+4) i))
        (fun i => readMail H false i (plan w E t H row i) (small i))
        (fun i => readMail H true i (plan w E t H rev i) (small i)) := by
      unfold small
      split
      · exact part.slicedPlans b c nd pos budget q width radius events safe ev one
      · exact part.selectivePlans b c nd pos budget q width radius hz hr events one
    have g := plansSmall l x d cut (decide_eq_true hx)
    exact ⟨g.1.trans f.1.symm, g.2.trans f.2.symm⟩
  have empty : full x = [] := a.untouched hit x mem
  have none : small x = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    have got : p ∈ full x := by
      unfold small at hp
      split at hp
      · exact part.slicedSubset q safe hp
      unfold full
      rw [part.collect_exact q 3 (by decide)]
      simp only [part.collect_exact q 2 (by decide)]
      unfold selectiveNotices at hp
      rw [part.selective_exact q] at hp
      exact flaggedSubset hp
    simp [empty] at got
  rw [none, empty]
  exact ⟨rfl,rfl⟩

/-- The same broadcast gives a cyclic witness for every potential caller,
including unrelated networks and devices leaving at cutover. -/
theorem Partition.callerPlans [DecidableEq α] (part : Partition w E t H h row rev parts)
    {rel : α → α → Prop}
    (history : ∀ x y, w.live t x → w.live t y → (together parts x y ↔ rel x y))
    {events : List (α × α)} (sep : events.Pairwise (independent rel))
    (valid : ∀ z r, (z,r) ∈ events → ¬rel z r ∧ w.live (t+5) z ∧ w.live (t+5) r)
    (pos : 0 < W) (budget : w.Budget E W k) (q : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k) :
    let mail := collect (fun x => decide (w.live (t+4) x)) row rev
      (collect (fun x => decide (w.live (t+3) x)) row rev (receipts w E t H row rev events))
    ∀ x, w.live (t+4) x → ∃ s : List α, x ∈ s ∧ s.Nodup ∧
      Plans H s (fun y => decide (w.live (t+4) y))
        (fun y => readMail H false y (plan w E t H row y) (mail y))
        (fun y => readMail H true y (plan w E t H rev y) (mail y)) := by
  intro mail x hx
  have live := w.earlier (show t ≤ t+4 by omega) hx
  obtain ⟨s, hs, mem⟩ := part.cover x live
  have a := part.installed s hs
  by_cases hit : ∃ p ∈ events, p.1 ∈ s ∨ p.2 ∈ s
  · obtain ⟨⟨z,r⟩, ev, side⟩ := hit
    obtain ⟨diff, hz, hr⟩ := valid z r ev
    obtain ⟨u,v,_,_,nd,cover,_,plans⟩ := part.eventPlans history sep ev diff hz hr pos budget q width radius
    have same := fun y hy => (history x y live (a.1.live y hy)).mp ⟨s,hs,mem,hy⟩
    exact ⟨_, (cover x).mpr ⟨live, side.imp (same z) (same r)⟩, nd, plans⟩
  refine ⟨s, mem, a.1.unique, ?_⟩
  intro l y r cut ay
  have quiet : mail y = [] := a.untouched hit y (by rw [cut]; simp)
  simp only [quiet, readMail]
  exact a.1.frozenPlans a.2.1 pos budget width radius
    (alive := fun u => decide (w.live (t+4) u))
    (fun _ hu => w.earlier (by omega) (of_decide_eq_true hu)) l y r cut ay

/-- Each endpoint chooses before the last departures. Only transport checks
survival; even asymmetric plans have a well-defined outcome. -/
noncomputable def cutover [DecidableEq α] (w : Mesh.World α) (E : Nat → α → α → Prop)
    (t : Nat) (f b : α → List α) (x y : α) : Bool :=
  let wants := fun u v => decide (u ≠ v ∧ (v ∈ f u ∨ v ∈ b u))
  decide (w.live (t+5) x) && switchLink (decide (E (t+4) x y))
    (decide (w.live (t+5) y)) (wants x y) (wants y x)

theorem cutover_self [DecidableEq α] (f b : α → List α) (x : α) :
    cutover w E t f b x x = false := by
  simp [cutover, switchLink]
  <;> cases decide (E (t+4) x x) <;> simp

theorem cutover_symm [DecidableEq α] (witness : ∀ u v, E t u v → E t v u)
    (q : Quiet w E t) (f b : α → List α) (x y : α) :
    cutover w E t f b x y = cutover w E t f b y x := by
  have swap : ∀ i ≤ 4, E (t+i) x y ↔ E (t+i) y x := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨witness x y, witness y x⟩
    | succ i ih =>
      intro hi
      rw [← Nat.add_assoc, q i (by omega), q i (by omega), ih (by omega)]
      exact and_congr_right fun _ => and_comm
  simp only [cutover, propext (swap 4 (by decide)), switchLink]
  ac_rfl

/-- Independent splices and untouched cycles install their reserves on one
transport trace. The final departures filter the readers, not the frozen order. -/
theorem Partition.concurrentBands [DecidableEq α] (part : Partition w E t H h row rev parts)
    {rel : α → α → Prop}
    (history : ∀ x y, w.live t x → w.live t y → (together parts x y ↔ rel x y))
    {events : List (α × α)} (sep : events.Pairwise (independent rel))
    (valid : ∀ z r, (z,r) ∈ events → ¬rel z r ∧ w.live (t+5) z ∧ w.live (t+5) r)
    (pos : 0 < W) (budget : w.Budget E W k) (q : Quiet w E t)
    (width : 25*k+1 ≤ H) (radius : h = H-10*k) :
    let mail := collect (fun x => decide (w.live (t+4) x)) row rev
      (collect (fun x => decide (w.live (t+3) x)) row rev (receipts w E t H row rev events))
    let f := fun x => readMail H false x (plan w E t H row x) (mail x)
    let b := fun x => readMail H true x (plan w E t H rev x) (mail x)
    let link := cutover w E t f b
    let installed := Band w E (t+5) H h (fun x => (f x).filter (link x))
      (fun x => (b x).filter (link x))
    (∀ x y, E (t+5) x y ↔ link x y = true) →
    (∀ z r, (z,r) ∈ events → ∃ s, installed s ∧
      ∀ x, x ∈ s ↔ w.live (t+5) x ∧ (rel x z ∨ rel x r)) ∧
    ∀ s, parts s → (¬∃ p ∈ events, p.1 ∈ s ∨ p.2 ∈ s) →
      installed (s.filter fun x => decide (w.live (t+5) x)) := by
  intro mail f b link installed trace
  let live := fun x => decide (w.live (t+5) x)
  let choose := fun x y => decide (x ≠ y ∧ (y ∈ f x ∨ y ∈ b x))
  have earlier (x : α) (hx : live x = true) : decide (w.live (t+4) x) = true :=
    decide_eq_true (w.earlier (by omega) (of_decide_eq_true hx))
  have all (x : α) (hx : w.live (t+5) x) : ∃ s, x ∈ s ∧ s.Nodup ∧ Plans H s live f b := by
    obtain ⟨s,mem,nd,p⟩ := part.callerPlans history sep valid pos budget q width radius x
      (w.earlier (by omega) hx)
    exact ⟨s,mem,nd,fun l y r cut hy => p l y r cut (earlier y hy)⟩
  have symm (x y : α) (e : E (t+5) x y) : E (t+5) y x := by
    have hx : w.live (t+5) x := of_decide_eq_true (Bool.and_eq_true_iff.mp ((trace x y).mp e)).1
    obtain ⟨s,hs,_⟩ := part.cover x (w.earlier (by omega) hx)
    apply (trace y x).mpr
    unfold link
    rw [cutover_symm (part.installed s hs).1.symm q f b y x]
    exact (trace x y).mp e
  have step (x : α) (hx : w.live (t+5) x) (y : α) : link x y =
      switchLink (decide (E (t+4) x y)) (live y) (choose x y) (choose y x) := by
    simp only [link, cutover, decide_eq_true hx, Bool.true_and, live, choose]
  constructor
  · intro z r ev
    obtain ⟨diff,hz,hr⟩ := valid z r ev
    obtain ⟨u,v,a,c,nd,cover,_,p⟩ := part.eventPlans history sep ev diff hz hr pos budget q width radius
    refine ⟨((u ++ [z]) ++ (v ++ [r])).filter live, ?_, ?_⟩
    · exact mergedBand a.1 a.2.1 c.1 c.2.1 hz hr nd pos budget q.hold width radius
        (fun l y d cut hy => p l y d cut (earlier y hy)) (fun x hx _ => all x hx)
        choose (fun _ _ => decide_eq_true_iff) link (fun x y => (trace x y).symm) symm step
    intro x
    rw [List.mem_filter, cover, show live x = true ↔ w.live (t+5) x from decide_eq_true_iff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨w.earlier (by omega) h.1,h.2⟩,h.1⟩⟩
  intro s hs miss
  have a := part.installed s hs
  refine renewalBand a.1 a.2.1 pos budget q.hold width radius ?_ (fun x hx _ => all x hx)
    choose (fun _ _ => decide_eq_true_iff) link (fun x y => (trace x y).symm) symm step
  intro x hx _
  have empty : mail x = [] := a.untouched miss x hx
  simp [f,b,empty,readMail]

/-- A shared event joins the two prior classes, without using survivor lists
as input to the history update. -/
def batchRelation (rel : α → α → Prop) (events : List (α × α)) (x y : α) : Prop :=
  rel x y ∨ ∃ p ∈ events, (rel x p.1 ∨ rel x p.2) ∧ (rel y p.1 ∨ rel y p.2)

/-- Assemble the installed bands into one reusable partition. Empty renewals
can coincide: only an actual survivor needs a unique output cycle. -/
theorem Partition.assemble [DecidableEq α] (part : Partition w E t H h row rev parts)
    {rel : α → α → Prop} {events : List (α × α)} {f b : α → List α}
    (history : ∀ x y, w.live t x → w.live t y → (together parts x y ↔ rel x y))
    (sep : events.Pairwise (independent rel))
    (valid : ∀ z r, (z,r) ∈ events → ¬rel z r ∧ w.live (t+5) z ∧ w.live (t+5) r)
    (bands : (∀ z r, (z,r) ∈ events → ∃ s, Band w E (t+5) H h f b s ∧
      ∀ x, x ∈ s ↔ w.live (t+5) x ∧ (rel x z ∨ rel x r)) ∧
      ∀ s, parts s → (¬∃ p ∈ events, p.1 ∈ s ∨ p.2 ∈ s) →
        Band w E (t+5) H h f b (s.filter fun x => decide (w.live (t+5) x))) :
    ∃ out, Partition w E (t+5) H h f b out ∧ ∀ x y, w.live (t+5) x → w.live (t+5) y →
      (together out x y ↔ batchRelation rel events x y) := by
  let live := fun x => decide (w.live (t+5) x)
  let hit := fun (s : List α) (p : α × α) => p.1 ∈ s ∨ p.2 ∈ s
  let merged := fun (p : α × α) (hp : p ∈ events) => (bands.1 p.1 p.2 hp).choose
  let out := fun d => (∃ p, ∃ hp : p ∈ events, d = merged p hp) ∨
    ∃ s, parts s ∧ (¬∃ p ∈ events, hit s p) ∧ d = s.filter live
  have same {s} (hs : parts s) {x} (hx : x ∈ s) {y} (hy : w.live (t+5) y) :
      rel x y ↔ y ∈ s := by
    rw [← history x y ((part.installed s hs).1.live x hx) (w.earlier (by omega) hy)]
    constructor
    · rintro ⟨d,hd,xd,yd⟩
      rwa [part.separate s hs d hd x hx xd]
    exact fun ys => ⟨s,hs,hx,ys⟩
  have meets {s} (hs : parts s) {x} (hx : x ∈ s) {p : α × α} (hp : p ∈ events) :
      (rel x p.1 ∨ rel x p.2) ↔ hit s p := by
    obtain ⟨_,hz,hr⟩ := valid p.1 p.2 hp
    exact or_congr (same hs hx hz) (same hs hx hr)
  have unique {s} (hs : parts s) {p q : α × α} (hp : p ∈ events) (hq : q ∈ events)
      (a : hit s p) (c : hit s q) : p = q := by
    have on := (part.installed s hs).1.live
    have all := fun x hx y hy => (history x y (on x hx) (on y hy)).mp ⟨s,hs,hx,hy⟩
    exact List.singleton_inj.mp ((isolatedEvent all sep hp a).symm.trans (isolatedEvent all sep hq c))
  have locate {s d x} (hs : parts s) (hx : x ∈ s) (hd : out d) (xd : x ∈ d) :
      (∃ p, ∃ hp : p ∈ events, hit s p ∧ d = merged p hp) ∨
      (¬∃ p ∈ events, hit s p) ∧ d = s.filter live := by
    rcases hd with ⟨p,hp,rfl⟩ | ⟨u,hu,miss,rfl⟩
    · exact .inl ⟨p,hp,(meets hs hx hp).mp (((bands.1 p.1 p.2 hp).choose_spec.2 x).mp xd).2,rfl⟩
    · obtain rfl := part.separate s hs u hu x hx (List.mem_filter.mp xd).1
      exact .inr ⟨miss,rfl⟩
  have installed : ∀ d, out d → Band w E (t+5) H h f b d := by
    rintro d (⟨p,hp,rfl⟩ | ⟨s,hs,miss,rfl⟩)
    · exact (bands.1 p.1 p.2 hp).choose_spec.1
    exact bands.2 s hs miss
  have cover : ∀ x, w.live (t+5) x → ∃ d, out d ∧ x ∈ d := by
    intro x hx
    obtain ⟨s,hs,xs⟩ := part.cover x (w.earlier (by omega) hx)
    by_cases h : ∃ p ∈ events, hit s p
    · obtain ⟨p,hp,a⟩ := h
      exact ⟨merged p hp,.inl ⟨p,hp,rfl⟩,((bands.1 p.1 p.2 hp).choose_spec.2 x).mpr
        ⟨hx,(meets hs xs hp).mpr a⟩⟩
    exact ⟨_,.inr ⟨s,hs,h,rfl⟩,List.mem_filter.mpr ⟨xs,decide_eq_true hx⟩⟩
  refine ⟨out,⟨installed,cover,?_⟩,?_⟩
  · intro d hd e he x xd xe
    obtain ⟨s,hs,xs⟩ := part.cover x (w.earlier (by omega) ((installed d hd).1.live x xd))
    rcases locate hs xs hd xd with ⟨p,hp,a,rfl⟩ | ⟨miss,rfl⟩ <;>
      rcases locate hs xs he xe with ⟨q,hq,c,rfl⟩ | ⟨none,rfl⟩
    · obtain rfl := unique hs hp hq a c
      rfl
    · exact (none ⟨p,hp,a⟩).elim
    · exact (miss ⟨q,hq,c⟩).elim
    · rfl
  intro x y hx hy
  obtain ⟨s,hs,xs⟩ := part.cover x (w.earlier (by omega) hx)
  constructor
  · rintro ⟨d,hd,xd,yd⟩
    rcases locate hs xs hd xd with ⟨p,hp,a,rfl⟩ | ⟨_,rfl⟩
    · exact .inr ⟨p,hp,(meets hs xs hp).mpr a,(((bands.1 p.1 p.2 hp).choose_spec.2 y).mp yd).2⟩
    exact .inl ((same hs xs hy).mpr (List.mem_filter.mp yd).1)
  rintro (old | ⟨p,hp,a,c⟩)
  · have ys := (same hs xs hy).mp old
    obtain ⟨d,hd,xd⟩ := cover x hx
    refine ⟨d,hd,xd,?_⟩
    rcases locate hs xs hd xd with ⟨p,hp,a,rfl⟩ | ⟨_,rfl⟩
    · exact ((bands.1 p.1 p.2 hp).choose_spec.2 y).mpr ⟨hy,(meets hs ys hp).mpr a⟩
    exact List.mem_filter.mpr ⟨ys,decide_eq_true hy⟩
  have spec := (bands.1 p.1 p.2 hp).choose_spec.2
  exact ⟨merged p hp,.inl ⟨p,hp,rfl⟩,(spec x).mpr ⟨hx,a⟩,(spec y).mpr ⟨hy,c⟩⟩

/-- Transport symmetry does not depend on any group remaining inhabited. -/
theorem History.symmetric [DecidableEq α] {rev : α → List α} {rel : α → α → Prop}
    (run : History w E H groups slots t row rev rel) : ∀ x y, E t x y → E t y x := by
  cases run with
  | start ids cover init online =>
    intro x y e
    obtain ⟨s, hs, hx⟩ := cover x (online x y e)
    have base := (init s hs).2.2
    obtain ⟨hy, ne⟩ := ((base x hx).2.2 y).mp e
    exact ((base y hy).2.2 x).mpr ⟨hx, Ne.symm ne⟩
  | advance _ _ _ _ _ _ _ _ _ _ symm _ => exact symm

/-- Renewal needs no protected device, even when the last group disappears.
The loss limit is used for coverage, not to define the transition. -/
theorem History.renewStep [DecidableEq α] {rev : α → List α} {rel : α → α → Prop}
    (run : History w E H groups slots t row rev rel) (q : Quiet w E t)
    (slot : slots (t/5) = none) :
    let f := plan w E t H row
    let b := plan w E t H rev
    let next := cutover w E t f b
    (∀ x y, E (t+5) x y ↔ next x y = true) →
      History w E H groups slots (t+5) (fun x => (f x).filter (next x))
        (fun x => (b x).filter (next x)) rel := by
  intro f b next trace
  refine run.advance q f b rel (.inl ⟨slot,rfl,rfl,rfl⟩)
    (fun x y => decide (x ≠ y ∧ (y ∈ f x ∨ y ∈ b x))) next (fun _ _ => by simp)
    (fun x y => (trace x y).symm) ?_ ?_
  · intro x y e
    apply (trace y x).mpr
    unfold next
    rw [cutover_symm run.symmetric q f b y x]
    exact (trace x y).mp e
  · intro x hx y
    simp only [next, cutover, decide_eq_true hx, Bool.true_and]

/-- A merge from the previous lists and the transport trace. No external
mailbox, target agreement or output symmetry certificate is needed. -/
theorem History.spliceStep [DecidableEq α] {rev : α → List α} {rel : α → α → Prop}
    (run : History w E H groups slots t row rev rel) (pos : 0 < W) (budget : w.Budget E W k)
    (width : 25*k+1 ≤ H) (q : Quiet w E t) {z r : α} (slot : slots (t/5) = some (z,r))
    (diff : ¬rel z r) (hz : w.live (t+5) z) (hr : w.live (t+5) r) :
    let mail := notices w E t H row rev z r
    let f := fun x => readMail H false x (plan w E t H row x) (mail x)
    let b := fun x => readMail H true x (plan w E t H rev x) (mail x)
    let next := cutover w E t f b
    (∀ x y, E (t+5) x y ↔ next x y = true) →
      History w E H groups slots (t+5) (fun x => (f x).filter (next x))
        (fun x => (b x).filter (next x)) (unite rel z r) := by
  intro mail f b next trace
  obtain ⟨parts, a, _⟩ := run.reserves pos budget width rfl
  obtain ⟨s, hs, _⟩ := a.cover z (w.earlier (by omega) hz)
  refine run.advance q f b _ (.inr ⟨z,r,mail,diff,hz,hr,slot,a.notices_exact q z r,rfl,rfl,rfl⟩)
    (fun x y => decide (x ≠ y ∧ (y ∈ f x ∨ y ∈ b x))) next (fun _ _ => by simp)
    (fun x y => (trace x y).symm) ?_ ?_
  · intro x y e
    apply (trace y x).mpr
    unfold next
    rw [cutover_symm (a.installed s hs).1.symm q f b y x]
    exact (trace x y).mp e
  · intro x hx y
    simp only [next, cutover, decide_eq_true hx, Bool.true_and]

end CycleRows
end MeshProtocol.Splice
