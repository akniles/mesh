import MeshProtocol.Survivors

namespace Mesh.Band.Roster

/-- Internal neighbors only. Send the same packet to every listed peer. -/
def packet (r u : Nat) (ns : List Nat) := ns.filter fun v =>
  decide ((ns.filter fun z => decide (min u v < z ∧ z < max u v)).length < r)

variable {w : World Nat} {side : Nat → Prop} {t r k W : Nat}
  {e : Nat → Nat → Nat → Prop} {ns : Nat → Nat → List Nat}
  {s : Roster w side t}

def Sorted (s : Roster w side t) :=
  ∀ i j, i < j → j < s.n → s.name i < s.name j

theorem Sorted.next (h : Sorted s) : Sorted s.next :=
  fun i j ij hj => h _ _ (s.mono i j ij hj) (s.bound j hj)

/-- The locally stored list has no duplicates, stale entries or foreign peers. -/
def Accurate (s : Roster w side t) (e : Nat → Nat → Nat → Prop)
    (ns : Nat → Nat → List Nat) := ∀ i, i < s.n →
  (ns t (s.name i)).Nodup ∧ ∀ u, u ∈ ns t (s.name i) ↔
    ∃ j, j < s.n ∧ s.name j = u ∧ s.graph e i j

theorem listed (ord : Sorted s) (acc : Accurate s e ns) {i j : Nat}
    (hi : i < s.n) (hj : j < s.n) (edge : s.graph e i j)
    (positive : 0 < r) (near : max i j ≤ min i j + r) :
    s.name j ∈ packet r (s.name i) (ns t (s.name i)) := by
  obtain ⟨nd, mem⟩ := acc i hi
  refine List.mem_filter.mpr ⟨(mem _).mpr ⟨j, hj, rfl, edge⟩, decide_eq_true ?_⟩
  let mid := (ns t (s.name i)).filter fun z => decide
    (min (s.name i) (s.name j) < z ∧ z < max (s.name i) (s.name j))
  have reflect : ∀ a b, a < s.n → b < s.n → s.name a < s.name b → a < b := by
    intro a b ha hb lt
    rcases Nat.lt_trichotomy a b with h|h|h
    · exact h
    · subst b; omega
    · have := ord b a h ha; omega
  have sub : mid ⊆ (List.range' (min i j + 1) (max i j - min i j - 1)).map s.name := by
    intro z hz
    obtain ⟨hz, between⟩ := List.mem_filter.mp hz
    obtain ⟨a, ha, rfl, _⟩ := (mem z).mp hz
    have b := of_decide_eq_true between
    have lo : min i j < a := by
      rcases Nat.le_total (s.name i) (s.name j) with h|h
      · have := reflect i a hi ha (by omega); omega
      · have := reflect j a hj ha (by omega); omega
    have up : a < max i j := by
      rcases Nat.le_total (s.name i) (s.name j) with h|h
      · have := reflect a j ha hj (by omega); omega
      · have := reflect a i ha hi (by omega); omega
    exact List.mem_map.mpr ⟨a, List.mem_range'.mpr ⟨a-(min i j+1), by omega, by simp; omega⟩, rfl⟩
  have len := (show mid.Nodup from nd.filter _).length_le_of_subset sub
  rw [List.length_map, List.length_range'] at len
  change mid.length < r
  omega

/-- Extra links cannot concentrate repair traffic once the band is present.
Every more distant peer has at least `r` closer intervening neighbors. -/
theorem packetNear (ord : Sorted s) (acc : Accurate s e ns)
    (band : covers (s.graph e) s.n r) {i j : Nat} (hi : i < s.n) (hj : j < s.n)
    (p : s.name j ∈ packet r (s.name i) (ns t (s.name i))) :
    max i j ≤ min i j + r := by
  apply Classical.byContradiction
  intro far
  let start := if i < j then i+1 else i-r
  let block := List.range' start r
  have bounds : ∀ a ∈ block, min i j < a ∧ a < max i j ∧ a < s.n := by
    intro a ha
    obtain ⟨d, hd, eq⟩ := List.mem_range'.mp ha
    simp [start] at eq; split at eq <;> omega
  have nd : (block.map s.name).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb ne eq =>
      ne (s.unique a b (bounds a ha).2.2 (bounds b hb).2.2 eq))
      (show block.Nodup from List.nodup_range')
  let mid := (ns t (s.name i)).filter fun z => decide
    (min (s.name i) (s.name j) < z ∧ z < max (s.name i) (s.name j))
  have sub : block.map s.name ⊆ mid := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    obtain ⟨lo, up, valid⟩ := bounds a ha
    refine List.mem_filter.mpr ⟨((acc i hi).2 _).mpr ⟨a, valid, rfl, ?_⟩, decide_eq_true ?_⟩
    · obtain ⟨d, hd, eq⟩ := List.mem_range'.mp ha
      simp [start] at eq
      by_cases h : i < j
      · simp only [h, ↓reduceIte] at eq
        exact band i a (by omega) valid (by omega)
      · simp only [h, ↓reduceIte] at eq
        have g := band a i (by omega) hi (by omega)
        exact ⟨g.2, g.1⟩
    · by_cases h : i < j
      · have := ord i a (by omega) valid; have := ord a j (by omega) hj; omega
      · have := ord j a (by omega) valid; have := ord a i (by omega) hi; omega
  have len := nd.length_le_of_subset sub
  simp [block] at len
  have short : mid.length < r := of_decide_eq_true (List.mem_filter.mp p).2
  omega

private theorem rankBound {i d : Nat} (xs : List Nat) (nd : xs.Nodup)
    (peers : ∀ x ∈ xs, ∃ j, j ≠ i ∧ s.name j = x ∧ max i j ≤ min i j + d) :
    xs.length ≤ 2*d := by
  let ranks := List.range' (i-d) d ++ List.range' (i+1) d
  have sub : xs ⊆ ranks.map s.name := by
    intro x hx
    obtain ⟨j, ne, rfl, near⟩ := peers x hx
    refine List.mem_map.mpr ⟨j, List.mem_append.mpr ?_, rfl⟩
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · exact .inl (List.mem_range'.mpr ⟨j-(i-d), by omega, by simp; omega⟩)
    · exact .inr (List.mem_range'.mpr ⟨j-(i+1), by omega, by simp; omega⟩)
  have len := nd.length_le_of_subset sub
  simp [ranks] at len
  omega

/-- Count either recipients or distinct senders by their ranks at send time. -/
theorem trafficBound (ord : Sorted s) (acc : Accurate s e ns)
    (band : covers (s.graph e) s.n r) {i : Nat} (hi : i < s.n)
    (xs : List Nat) (nd : xs.Nodup)
    (peers : ∀ x ∈ xs, ∃ j, j < s.n ∧ j ≠ i ∧ s.name j = x ∧
      (x ∈ packet r (s.name i) (ns t (s.name i)) ∨
       s.name i ∈ packet r x (ns t x))) : xs.length ≤ 2*r := by
  apply rankBound (s := s) (i := i) xs nd
  intro x hx
  obtain ⟨j, hj, ne, rfl, p⟩ := peers x hx
  refine ⟨j, ne, rfl, ?_⟩
  rcases p with p|p
  · exact packetNear ord acc band hi hj p
  · have := packetNear ord acc band hj hi p; omega

theorem packetLength (ord : Sorted s) (acc : Accurate s e ns)
    (band : covers (s.graph e) s.n r) {i : Nat} (hi : i < s.n)
    (simple : ¬ e t (s.name i) (s.name i)) :
    (packet r (s.name i) (ns t (s.name i))).length ≤ 2*r := by
  apply trafficBound ord acc band hi _ ((acc i hi).1.filter _)
  intro x hx
  obtain ⟨j, hj, rfl, g⟩ := ((acc i hi).2 x).mp (List.mem_filter.mp hx).1
  exact ⟨j, hj, by intro eq; subst j; exact simple g.1, rfl, .inl hx⟩

/-- A call based on the previous round's inbox. The sender must survive
delivery, not the subsequent round in which the caller acts. Here `ns`
models one side's internal messaging layer (empty outside that side).
Coverage only needs accuracy on this side: additional packets cannot
suppress a required call. -/
def request (w : World Nat) (ns : Nat → Nat → List Nat) (t r x y : Nat) :=
  x ≠ y ∧ w.live (t+1) x ∧ ∃ v, w.live (t+1) v ∧
    x ∈ packet r v (ns t v) ∧ y ∈ packet r v (ns t v)

private def distinctIDs : List Nat → List Nat
  | [] => []
  | a :: rest => if a ∈ rest then distinctIDs rest else a :: distinctIDs rest

private theorem distinctSpec (xs : List Nat) :
    (distinctIDs xs).Nodup ∧ ∀ y, y ∈ distinctIDs xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [distinctIDs]
  | cons a xs ih =>
    rw [distinctIDs]
    split
    · rename_i h
      refine ⟨ih.1, fun y => ?_⟩
      rw [ih.2, List.mem_cons]
      exact ⟨Or.inr, fun p => p.elim (fun eq => eq.symm ▸ h) id⟩
    · rename_i h
      simp [List.nodup_cons, ih.1, ih.2, h]

/-- Process the delivered packets locally, without querying target liveness. -/
def targets (x : Nat) (box : List (List Nat)) :=
  distinctIDs (box.flatten.filter fun y => decide (x ≠ y))

theorem targetsSpec {x : Nat} (live : w.live (t+1) x) (box : List (List Nat))
    (delivery : ∀ p, p ∈ box ↔ ∃ v, w.live (t+1) v ∧
      x ∈ packet r v (ns t v) ∧ p = packet r v (ns t v)) :
    (targets x box).Nodup ∧ ∀ y, y ∈ targets x box ↔ request w ns t r x y := by
  refine ⟨(distinctSpec _).1, fun y => ?_⟩
  unfold targets
  rw [(distinctSpec _).2, List.mem_filter, List.mem_flatten, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p, hp, hy⟩, ne⟩
    obtain ⟨v, lv, hx, rfl⟩ := (delivery p).mp hp
    exact ⟨ne, live, v, lv, hx, hy⟩
  · rintro ⟨ne, _, v, lv, hx, hy⟩
    exact ⟨⟨_, (delivery _).mpr ⟨v, lv, hx, rfl⟩, hy⟩, ne⟩

/-- Count the union of callers and targets, including attempts to stale IDs.
Only internal senders contribute: the other side uses a separate inbox. -/
theorem requestBound (ord : Sorted s) (acc : Accurate s e ns)
    (band : covers (s.graph e) s.n r) (isolated : ∀ v, ¬ side v → ns t v = [])
    {i : Nat} (hi : i < s.n) (xs : List Nat) (nd : xs.Nodup)
    (peers : ∀ x ∈ xs, request w ns t r (s.name i) x ∨ request w ns t r x (s.name i)) :
    xs.length ≤ 4*r := by
  suffices xs.length ≤ 2*(2*r) by omega
  apply rankBound (s := s) (i := i) xs nd
  intro x hx
  obtain ⟨ne, v, lv, p, q⟩ : s.name i ≠ x ∧ ∃ v, w.live (t+1) v ∧
      s.name i ∈ packet r v (ns t v) ∧ x ∈ packet r v (ns t v) := by
    rcases peers x hx with ⟨ne, _, h⟩ | ⟨ne, _, v, lv, q, p⟩
    · exact ⟨ne, h⟩
    · exact ⟨Ne.symm ne, v, lv, p, q⟩
  have sv : side v := by
    apply Classical.byContradiction
    intro h
    simp [isolated v h, packet] at p
  obtain ⟨a, ha, rfl⟩ := (s.members v).mpr ⟨sv, w.earlier (by omega) lv⟩
  obtain ⟨j, hj, rfl, _⟩ := ((acc a ha).2 x).mp (List.mem_filter.mp q).1
  have := packetNear ord acc band ha hi p
  have := packetNear ord acc band ha hj q
  exact ⟨j, by intro eq; subst j; contradiction, rfl, by omega⟩

/-- Internal link transition on surviving distinct endpoints. Both ends can
 veto retention. A caller never vetoes its own call; all calls are accepted. -/
def update (w : World Nat) (e : Nat → Nat → Nat → Prop)
    (ns : Nat → Nat → List Nat) (t r x y : Nat) :=
  let C := request w ns t r
  let keep := fun a b => ¬ e (t+1) a b ∨ b ∈ packet r a (ns (t+1) a) ∨ C a b
  keep x y ∧ keep y x ∧ (e (t+1) x y ∨ C x y ∨ C y x)

theorem installed (ord : Sorted s) (acc : Accurate s e ns) (cur : Accurate s.next e ns)
    (pos : 0 < W) (budget : w.Budget e W k) (wide : 3*k+1 ≤ r)
    (old : covers (s.graph e) s.n r) (now : covers (s.next.graph e) s.next.n r)
    (run : ∀ x y, side x → side y → w.live (t+2) x → w.live (t+2) y → x ≠ y →
      (e (t+2) x y ↔ update w e ns t r x y)) :
    covers (s.next.next.graph e) s.next.next.n r := by
  intro a b ab hb near
  have ha := Nat.lt_trans ab hb
  obtain ⟨sa, la⟩ := (s.next.next.members _).mp ⟨a, ha, rfl⟩
  obtain ⟨sb, lb⟩ := (s.next.next.members _).mp ⟨b, hb, rfl⟩
  have ne := Nat.ne_of_lt (ord.next.next a b ab hb)
  refine ⟨(run _ _ sa sb la lb ne).mpr ?_, (run _ _ sb sa lb la (Ne.symm ne)).mpr ?_⟩ <;>
    have xy := s.next.mono a b ab hb <;>
    have hx := s.next.bound a ha <;> have hy := s.next.bound b hb <;>
    have h := preserve (s.wave pos budget) (s.next.wave pos budget) wide old now a b ab hb near <;>
    change (s.next.back b ≤ s.next.back a+r ∧ s.next.graph e (s.next.back a) (s.next.back b)) ∨
      dial (s.wave pos budget) r (s.next.back a) (s.next.back b) at h
  all_goals
    rcases h with ⟨short, link⟩ | ⟨v, xv, vy, left, right, l, d⟩
    · have p := listed ord.next cur hx hy link (r := r) (by omega) (by omega)
      have q := listed ord.next cur hy hx ⟨link.2, link.1⟩ (r := r) (by omega) (by omega)
      first | exact ⟨.inr (.inl p), .inr (.inl q), .inl link.1⟩
            | exact ⟨.inr (.inl q), .inr (.inl p), .inl link.2⟩
    · have hv := Nat.lt_trans vy hy
      have lv := ((s.next.members _).mp ⟨v, hv, rfl⟩).2
      change s.back v ≤ s.back (s.next.back a) + r at left
      change s.back (s.next.back b) ≤ s.back v + r at right
      have := s.mono _ _ xv hv
      have := s.mono _ _ vy hy
      have p := listed ord acc (s.bound v hv) (s.bound _ hx) ⟨l.2, l.1⟩ (r := r) (by omega) (by omega)
      have q := listed ord acc (s.bound v hv) (s.bound _ hy) d (r := r) (by omega) (by omega)
      have c : request w ns t r (s.next.next.name a) (s.next.next.name b) :=
        ⟨ne, w.earlier (by omega) la, _, lv, p, q⟩
      have f : request w ns t r (s.next.next.name b) (s.next.next.name a) :=
        ⟨Ne.symm ne, w.earlier (by omega) lb, _, lv, q, p⟩
      first | exact ⟨.inr (.inr c), .inr (.inr f), .inr (.inl c)⟩
            | exact ⟨.inr (.inr f), .inr (.inr c), .inr (.inl f)⟩

/-- The cut counts IDs at or below the introduction ID. Only the analysis
    uses ranks. Up to p candidates on each side form a contiguous interval. -/
def AtFront (cut p i : Nat) := cut ≤ i+p ∧ i < cut+p

theorem frontNear {cut p i j : Nat} (hi : i < s.n) (hj : j < s.n)
    (a : AtFront cut p i) (b : AtFront cut p j) (width : 2*p ≤ r+1) :
    s.NearPair r (s.name i) (s.name j) := by
  unfold AtFront at a b
  exact ⟨i,j,hi,hj,rfl,rfl,by omega,by omega⟩

/-- Keep up to p IDs on each side of z, counting z on the lower side. -/
def closer (z v x : Nat) := decide (v < x ∧ x ≤ z ∨ z < x ∧ x < v)

def offer (z p : Nat) (ids : List Nat) := ids.filter fun v =>
  decide ((ids.filter (closer z v)).length < p)

/-- A sender anywhere on the frontier can include every frontier member
    using its internal packet and itself, even after the anchor has left. -/
theorem localOffer (ord : Sorted s) (acc : Accurate s e ns)
    (band : covers (s.graph e) s.n r) {i j cut p z : Nat}
    (splitAtID : ∀ a, a < s.n → (s.name a ≤ z ↔ a < cut))
    (hi : i < s.n) (hj : j < s.n) (a : AtFront cut p i) (b : AtFront cut p j)
    (width : 2*p ≤ r+1) (noLoop : ¬ e t (s.name i) (s.name i)) :
    s.name j ∈ offer z p (s.name i :: packet r (s.name i) (ns t (s.name i))) := by
  let ids := s.name i :: packet r (s.name i) (ns t (s.name i))
  obtain ⟨nd, mem⟩ := acc i hi
  have clean : ids.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,nd.filter _⟩
    intro h
    obtain ⟨d,_,eq,edge⟩ := (mem _).mp (List.mem_filter.mp h).1
    have g : e t (s.name i) (s.name d) := edge.1
    rw [eq] at g
    exact noLoop g
  refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
  · by_cases eq : s.name i = s.name j
    · exact List.mem_cons.mpr (.inl eq.symm)
    have near := frontNear hi hj a b width
    have g : s.graph e i j := ⟨near.link eq band,
      (frontNear hj hi b a width).link (Ne.symm eq) band⟩
    unfold AtFront at a b
    exact List.mem_cons.mpr (.inr (listed ord acc hi hj g (by omega) (by omega)))
  · let mid := ids.filter (closer z (s.name j))
    let start := if j < cut then j+1 else cut
    have sub : mid ⊆ (List.range' start (p-1)).map s.name := by
      intro x hx
      obtain ⟨hx,hc⟩ := List.mem_filter.mp hx
      have rank : ∃ d, d < s.n ∧ s.name d = x := by
        rcases List.mem_cons.mp hx with eq|h
        · exact ⟨i,hi,eq.symm⟩
        obtain ⟨d,hd,eq,_⟩ := (mem _).mp (List.mem_filter.mp h).1
        exact ⟨d,hd,eq⟩
      obtain ⟨d,hd,rfl⟩ := rank
      have l := splitAtID d hd
      have u := splitAtID j hj
      have lt : d < j → s.name d < s.name j := fun h => ord _ _ h hj
      have gt : j < d → s.name j < s.name d := fun h => ord _ _ h hd
      unfold closer at hc
      have c := of_decide_eq_true hc
      unfold AtFront at b
      have bounds : start ≤ d ∧ d < start + (p-1) := by
        by_cases eq : d = j
        · subst d; omega
        unfold start; split <;> omega
      exact List.mem_map.mpr ⟨d,List.mem_range'.mpr ⟨d-start,by omega,by simp; omega⟩,rfl⟩
    have len := (show mid.Nodup from clean.filter _).length_le_of_subset sub
    rw [List.length_map,List.length_range'] at len
    change mid.length < p
    unfold AtFront at b
    omega

/-- Enumerate one half in increasing distance from the cut, for analysis only.
    Filtering by survival keeps this order even when the anchor disappears. -/
def half (s : Roster w side t) (cut : Nat) (lower : Bool) :=
  (List.range (if lower then cut else s.n-cut)).map fun d =>
    s.name (if lower then cut-1-d else cut+d)

theorem halfRank {cut p x : Nat} {lower : Bool} (bound : cut ≤ s.n)
    (hx : x ∈ (s.half cut lower).take p) :
    ∃ j, j < s.n ∧ AtFront cut p j ∧ s.name j = x := by
  unfold half at hx
  rw [← List.map_take] at hx
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  rw [List.take_range] at hd
  have := List.mem_range.mp hd
  unfold AtFront
  refine ⟨_,?_,?_,rfl⟩ <;> cases lower <;> simp at this ⊢ <;> omega

/-- The immediate local offer already contains the nearest surviving IDs on
    either half three transitions later. This does not install a crossing. -/
theorem futureOffer (pos : 0 < W) (budget : w.Budget e W k) (positive : 0 < k)
    (ord : Sorted s) (acc : Accurate s e ns)
    (first : covers (s.graph e) s.n r)
    (second : covers (s.next.graph e) s.next.n r)
    (third : covers (s.next.next.graph e) s.next.next.n r)
    {i cut z : Nat} (bound : cut ≤ s.n)
    (splitAtID : ∀ a, a < s.n → (s.name a ≤ z ↔ a < cut))
    (hi : i < s.n) (a : AtFront cut (5*k+1) i)
    (width : 2*(5*k+1) ≤ r+1) (noLoop : ¬ e t (s.name i) (s.name i))
    (stay : Nat → Bool) (exactStay : ∀ x, stay x = true ↔ w.live (t+3) x)
    (lower : Bool) :
    ((s.half cut lower).filter stay).take (2*k+1) ⊆
      offer z (5*k+1) (s.name i :: packet r (s.name i) (ns t (s.name i))) := by
  have live : ∀ x ∈ s.half cut lower, w.live t x := by
    intro x hx
    obtain ⟨j,hj,_,eq⟩ := halfRank bound (p := (s.half cut lower).length)
      (lower := lower) (x := x) (by simpa using hx)
    exact ((s.members x).mp ⟨j,hj,eq⟩).2
  have nd : (s.half cut lower).Nodup := by
    unfold half
    rw [List.Nodup, List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro d f hd hf lt eq
    cases lower <;> simp at hd hf eq <;>
      have same := s.unique _ _ (by omega) (by omega) eq <;> omega
  intro x hx
  have old := bandOffer pos budget positive nd live stay (fun y _ => exactStay y)
    (s := s) (r := r) (by
      intro y hy v hv
      obtain ⟨j,hj,b,rfl⟩ := halfRank bound hy
      obtain ⟨l,hl,c,rfl⟩ := halfRank bound hv
      exact frontNear hj hl b c width) first second third hx
  obtain ⟨j,hj,b,rfl⟩ := halfRank bound old
  exact localOffer ord acc first splitAtID hi hj a b width noLoop

theorem halfOrder (ord : Sorted s) {cut : Nat} (bound : cut ≤ s.n)
    (lower : Bool) : (s.half cut lower).Pairwise
      (fun x y => if lower then y < x else x < y) := by
  unfold half
  rw [List.pairwise_map]
  apply List.pairwise_lt_range.imp_of_mem
  intro d f hd hf lt
  cases lower <;> simp at hd hf ⊢ <;> apply ord <;> omega

theorem halfMem {cut z : Nat} (bound : cut ≤ s.n)
    (splitID : ∀ i, i < s.n → (s.name i ≤ z ↔ i < cut)) (lower : Bool) (x : Nat) :
    x ∈ s.half cut lower ↔ (side x ∧ w.live t x) ∧ (x ≤ z ↔ lower = true) := by
  rw [← s.members]
  unfold half
  rw [List.mem_map]
  constructor
  · rintro ⟨d,hd,rfl⟩
    rw [List.mem_range] at hd
    refine ⟨⟨_,?_,rfl⟩,?_⟩
    · cases lower <;> simp at hd ⊢ <;> omega
    · rw [splitID _ (by cases lower <;> simp at hd ⊢ <;> omega)]
      cases lower <;> simp at hd ⊢ <;> omega
  · rintro ⟨⟨i,hi,rfl⟩,h⟩
    rw [splitID i hi] at h
    cases lower
    · refine ⟨i-cut,?_,?_⟩ <;> simp at h ⊢ <;> first | omega | congr 1 <;> omega
    · refine ⟨cut-1-i,?_,?_⟩ <;> simp at h ⊢ <;> first | omega | congr 1 <;> omega

/-- Recomputing positions around the same ID gives exactly the surviving
    sequence, even with an independently enumerated later roster. -/
theorem halfSurvivors {u cut fresh z : Nat} {q : Roster w side u} (time : t ≤ u)
    (old : Sorted s) (now : Sorted q) (b : cut ≤ s.n) (c : fresh ≤ q.n)
    (before : ∀ i, i < s.n → (s.name i ≤ z ↔ i < cut))
    (afterID : ∀ i, i < q.n → (q.name i ≤ z ↔ i < fresh))
    (stay : Nat → Bool) (exactStay : ∀ x, stay x = true ↔ w.live u x) (lower : Bool) :
    (s.half cut lower).filter stay = q.half fresh lower := by
  have a := (halfOrder old b lower).filter stay
  have d := halfOrder now c lower
  refine List.Perm.eq_of_pairwise (by
    intro x y _ _ h g
    cases lower <;> simp at h g <;> omega) a d ?_
  apply (List.perm_ext_iff_of_nodup (a.imp (by
    intro x y h; cases lower <;> simp at h <;> omega)) (d.imp (by
    intro x y h; cases lower <;> simp at h <;> omega))).mpr
  intro x
  rw [List.mem_filter, halfMem b before, halfMem c afterID, exactStay]
  exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
    fun h => ⟨⟨⟨h.1.1,w.earlier time h.1.2⟩,h.2⟩,h.1.2⟩⟩

/-- The sender uses only the old packet. The new roster and both rank cuts
    describe the guarantee, not inputs to the sender. -/
theorem refreshedOffer (pos : 0 < W) (budget : w.Budget e W k) (positive : 0 < k)
    (ord : Sorted s) (acc : Accurate s e ns)
    (first : covers (s.graph e) s.n r)
    (second : covers (s.next.graph e) s.next.n r)
    (third : covers (s.next.next.graph e) s.next.next.n r)
    {i cut fresh z : Nat} (bound : cut ≤ s.n)
    (before : ∀ a, a < s.n → (s.name a ≤ z ↔ a < cut))
    (hi : i < s.n) (a : AtFront cut (5*k+1) i)
    (width : 2*(5*k+1) ≤ r+1) (noLoop : ¬ e t (s.name i) (s.name i))
    {q : Roster w side (t+3)} (now : Sorted q) (c : fresh ≤ q.n)
    (afterID : ∀ j, j < q.n → (q.name j ≤ z ↔ j < fresh)) (lower : Bool) :
    (q.half fresh lower).take (2*k+1) ⊆
      offer z (5*k+1) (s.name i :: packet r (s.name i) (ns t (s.name i))) := by
  classical
  let stay := fun x => decide (w.live (t+3) x)
  have exactStay : ∀ x, stay x = true ↔ w.live (t+3) x := fun _ => decide_eq_true_iff
  rw [← halfSurvivors (by omega) ord now bound c before afterID stay exactStay lower]
  exact futureOffer pos budget positive ord acc first second third bound before hi a width
    noLoop stay exactStay lower

private theorem keptPrefix {x p : Nat} {xs : List Nat} (f : Nat → Bool)
    (hx : x ∈ xs.take p) (keep : f x = true) : x ∈ (xs.filter f).take p := by
  induction xs generalizing p with
  | nil => simp at hx
  | cons y ys ih =>
    cases p with
    | zero => simp at hx
    | succ p =>
      rw [List.take_succ_cons] at hx
      rcases List.mem_cons.mp hx with rfl | h
      · simp [keep]
      have m := ih h
      cases hy : f y with
      | true => simp [hy,m]
      | false => simpa [List.filter_cons,hy] using
          List.take_subset_take_left (ys.filter f) (Nat.le_succ p) m

theorem Sorted.cutAt (ord : Sorted s) (z : Nat) :
    ∃ c ≤ s.n, ∀ i, i < s.n → (s.name i ≤ z ↔ i < c) := by
  suffices ∀ n ≤ s.n, ∃ c ≤ n, ∀ i, i < n → (s.name i ≤ z ↔ i < c) from
    this _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => exact fun _ => ⟨0, by omega, by intros; omega⟩
  | succ n ih =>
    intro hn
    by_cases h : s.name n ≤ z
    · refine ⟨n+1, by omega, fun i hi => iff_of_true ?_ hi⟩
      by_cases eq : i = n
      · exact eq ▸ h
      have := ord i n (by omega) hn
      omega
    obtain ⟨c,hc,m⟩ := ih (by omega)
    refine ⟨c, by omega, fun i hi => ?_⟩
    by_cases eq : i = n
    · subst i; omega
    exact m i (by omega)

/-- The relay filters its own packet at the same fixed ID cut. Deletions
    can only improve the positions of both the relay and the future caller.
    The relay need not survive the dial. -/
theorem relayPacket (pos : 0 < W) (budget : w.Budget e W k) (positive : 0 < k)
    (ord : Sorted s) (later : Accurate s.next e ns)
    (simple : ∀ b, ¬ e (t+1) b b)
    (first : covers (s.graph e) s.n r) (second : covers (s.next.graph e) s.next.n r)
    (third : covers (s.next.next.graph e) s.next.next.n r)
    {cut fresh z x y : Nat} (bound : cut ≤ s.n)
    (before : ∀ i, i < s.n → (s.name i ≤ z ↔ i < cut))

    (width : 2*(5*k+1) ≤ r+1)
    {q : Roster w side (t+3)} (now : Sorted q) (c : fresh ≤ q.n)
    (afterID : ∀ j, j < q.n → (q.name j ≤ z ↔ j < fresh)) (lower : Bool)
    (target : x ∈ (q.half fresh lower).take (2*k+1))
    {xs : List Nat} (dx : xs.Nodup) (my : y ∈ xs) (ly : w.live (t+3) y)
    (left : ∀ a ∈ xs, w.live t a)
    (cross : ∀ a ∈ xs.take (2*k+1), ∀ b ∈ (s.half cut lower).take (2*k+1),
      e t a b ∧ e t b a)
    (keep : ∀ a ∈ xs.take (2*k+1), ∀ b ∈ (s.half cut lower).take (2*k+1),
      w.live (t+1) a → w.live (t+1) b → e t a b → e (t+1) a b) :
    ∃ a ∈ xs.take (2*k+1), ∃ b ∈ (s.half cut lower).take (2*k+1),
      w.live (t+1) a ∧ w.live (t+2) b ∧ e t a b ∧ e t b a ∧
      x ∈ offer z (5*k+1) (b :: packet r b (ns (t+1) b)) := by
  classical
  have lx := ((halfMem c afterID lower x).mp (List.mem_of_mem_take target)).1.2
  let stay := fun v => decide (w.live (t+3) v)
  have exactStay : ∀ v, stay v = true ↔ w.live (t+3) v := fun _ => decide_eq_true_iff
  rw [← halfSurvivors (by omega) ord now bound c before afterID stay exactStay lower] at target
  have mx := (List.mem_filter.mp (List.mem_of_mem_take target)).1
  have nd : (s.half cut lower).Nodup := (halfOrder ord bound lower).imp (by
    intro a b h; cases lower <;> simp at h <;> omega)
  have live := fun v hv => ((halfMem bound before lower v).mp hv).1.2
  obtain ⟨a,ha,b,hb,la,lb,ab,ba⟩ := prefixHandoff pos budget dx nd my mx ly lx left live cross keep
  refine ⟨a,ha,b,hb,la,lb,ab,ba,?_⟩
  have old := bandOffer pos budget positive nd live stay (fun v _ => exactStay v)
    (s := s) (r := r) (by
      intro u hu v hv
      obtain ⟨i,hi,f,rfl⟩ := halfRank bound hu
      obtain ⟨j,hj,g,rfl⟩ := halfRank bound hv
      exact frontNear hi hj f g width) first second third target
  obtain ⟨mid,cm,middle⟩ := ord.next.cutAt z
  let alive := fun v => decide (w.live (t+1) v)
  have liveNow : ∀ v, alive v = true ↔ w.live (t+1) v := fun _ => decide_eq_true_iff
  have mb := keptPrefix alive hb ((liveNow b).mpr (w.earlier (by omega) lb))
  have mc := keptPrefix alive old ((liveNow x).mpr (w.earlier (by omega) lx))
  rw [halfSurvivors (by omega) ord ord.next bound cm before middle alive liveNow lower] at mb mc
  obtain ⟨i,hi,f,rfl⟩ := halfRank cm mb
  obtain ⟨j,hj,g,rfl⟩ := halfRank cm mc
  exact localOffer ord.next later second middle hi hj (by unfold AtFront at f ⊢; omega)
    g width (simple _)

/-- A sender on the frontier cannot expand the set of bridge endpoints.
A remote candidate has a full half-frontier ahead of it in the packet. -/
theorem offerFront (ord : Sorted s) (acc : Accurate s e ns)
    (band : covers (s.graph e) s.n r) {i cut p z x : Nat}
    (bound : cut ≤ s.n) (splitAtID : ∀ a, a < s.n → (s.name a ≤ z ↔ a < cut))
    (hi : i < s.n) (a : AtFront cut p i) (width : 2*p ≤ r+1)
    (noLoop : ¬ e t (s.name i) (s.name i))
    (mem : x ∈ offer z p (s.name i :: packet r (s.name i) (ns t (s.name i)))) :
    ∃ j, j < s.n ∧ s.name j = x ∧ AtFront cut p j := by
  have rank : ∃ j, j < s.n ∧ s.name j = x := by
    rcases List.mem_cons.mp (List.mem_filter.mp mem).1 with eq|h
    · exact ⟨i,hi,eq.symm⟩
    obtain ⟨j,hj,eq,_⟩ := ((acc i hi).2 _).mp (List.mem_filter.mp h).1
    exact ⟨j,hj,eq⟩
  obtain ⟨j,hj,rfl⟩ := rank
  refine ⟨j,hj,rfl,?_⟩
  apply Classical.byContradiction
  intro far
  let block := List.range' (if j < cut then cut-p else cut) p
  have bounds : ∀ d ∈ block, d < s.n ∧ AtFront cut p d ∧
      (j < d ∧ d < cut ∨ cut ≤ d ∧ d < j) := by
    intro d hd
    obtain ⟨l,hl,eq⟩ := List.mem_range'.mp hd
    unfold AtFront at far ⊢
    simp at eq; split at eq <;> omega
  have nd : (block.map s.name).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {b d} hb hd ne eq =>
      ne (s.unique b d (bounds b hb).1 (bounds d hd).1 eq))
      (show block.Nodup from List.nodup_range')
  let ids := s.name i :: packet r (s.name i) (ns t (s.name i))
  have sub : block.map s.name ⊆ ids.filter (closer z (s.name j)) := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv
    obtain ⟨valid,front,between⟩ := bounds d hd
    have packetMem := localOffer ord acc band splitAtID hi valid a front width noLoop
    refine List.mem_filter.mpr ⟨(List.mem_filter.mp packetMem).1,decide_eq_true ?_⟩
    rcases between with l|u
    · exact .inl ⟨ord _ _ l.1 valid,(splitAtID d valid).mpr l.2⟩
    · have := splitAtID d valid
      exact .inr ⟨by omega,ord _ _ u.2 hj⟩
  have len := nd.length_le_of_subset sub
  simp only [List.length_map,block,List.length_range'] at len
  exact Nat.not_lt_of_ge len (of_decide_eq_true (List.mem_filter.mp mem).2)

/-- Retention needs no expiry for frontier membership: surviving endpoints
only move closer to the same ID cut, even if its owner leaves. -/
theorem frontNext {cut fresh p z j : Nat} (c : fresh ≤ s.next.n)
    (before : ∀ i, i < s.n → (s.name i ≤ z ↔ i < cut))
    (afterID : ∀ i, i < s.next.n → (s.next.name i ≤ z ↔ i < fresh))
    (hj : j < s.next.n) (old : AtFront cut p (s.back j)) : AtFront fresh p j := by
  have same : ∀ i, i < s.next.n → (s.back i < cut ↔ i < fresh) := by
    intro i hi
    exact (before _ (s.bound i hi)).symm.trans (afterID i hi)
  unfold AtFront at old ⊢
  by_cases low : j < fresh
  · have last := (same (fresh-1) (by omega)).mpr (by omega)
    have gap := s.contract j (fresh-1) (by omega) (show fresh-1 < s.next.n by omega)
    omega
  · have first := same fresh (by omega)
    have gap := s.contract fresh j (by omega) hj
    omega

end Mesh.Band.Roster
