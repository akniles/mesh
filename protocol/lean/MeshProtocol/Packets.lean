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

/-- A call based on the previous round's inbox. The sender must survive
delivery, not the subsequent round in which the caller acts. Here `ns`
models one side's internal messaging layer (empty outside that side).
Coverage only needs accuracy on this side: additional packets cannot
suppress a required call. -/
def request (w : World Nat) (ns : Nat → Nat → List Nat) (t r x y : Nat) :=
  x ≠ y ∧ w.live (t+1) x ∧ ∃ v, w.live (t+1) v ∧
    x ∈ packet r v (ns t v) ∧ y ∈ packet r v (ns t v)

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

end Mesh.Band.Roster
