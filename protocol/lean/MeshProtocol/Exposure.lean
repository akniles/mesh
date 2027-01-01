import MeshProtocol.Packets

namespace Mesh.Band.Roster

variable {w : World Nat} {side : Nat → Prop} {t z p r : Nat}
  {e : Nat → Nat → Nat → Prop} {ns : Nat → Nat → List Nat}

/-- Overestimate all IDs on one side that can participate in a bridge.
Start at the introducer. Keep old IDs even in delayed messages, and allow
any live participant to expand through either local filter (offer or share).
A real execution must still exclude other sources, including startup mail. -/
inductive Exposed (w : World Nat) (ns : Nat → Nat → List Nat) (t z p r : Nat) :
    Nat → Nat → Prop where
  | anchor : Exposed w ns t z p r 0 z
  | carry {d x} : Exposed w ns t z p r d x → Exposed w ns t z p r (d+1) x
  | expand {d a x} : Exposed w ns t z p r d a → w.live (t+d) a →
      x ∈ offer z p (a :: packet r a (ns (t+d) a)) → Exposed w ns t z p r (d+1) x

/-- Count the expansion before applying departures. IDs mailed now may be
offline by the time they are called. -/
theorem samplingBound (s : Roster w side t) (ord : Sorted s) (anchor : side z)
    (positive : 0 < p) (width : 2*p ≤ r+1)
    (layout : ∀ d, ∀ q : Roster w side (t+d), Sorted q →
      Accurate q e ns ∧ covers (q.graph e) q.n r)
    (simple : ∀ u x, ¬ e u x x) (d : Nat) (xs : List Nat) (nd : xs.Nodup)
    (sources : ∀ x ∈ xs, Exposed w ns t z p r (d+1) x ∧ w.live (t+d) x) :
    xs.length ≤ 2*p := by
  have inv : ∀ n, ∃ q : Roster w side (t+n), Sorted q ∧ ∃ c ≤ q.n,
      (∀ i, i < q.n → (q.name i ≤ z ↔ i < c)) ∧
      ∀ x, Exposed w ns t z p r n x → w.live (t+n) x →
        ∃ i, i < q.n ∧ q.name i = x ∧ AtFront c p i := by
    intro n
    induction n with
    | zero =>
      obtain ⟨c,hc,splitID⟩ := ord.cutAt z
      refine ⟨s,ord,c,hc,splitID,?_⟩
      intro x src live
      cases src
      obtain ⟨i,hi,eq⟩ := (s.members z).mpr ⟨anchor,live⟩

      have lt := (splitID i hi).mp (by omega)
      have last : c ≤ i+1 := by
        apply Classical.byContradiction
        intro h
        have a := (splitID (i+1) (by omega)).mpr (by omega)
        have b := ord i (i+1) (by omega) (by omega)
        omega
      exact ⟨i,hi,eq,by unfold AtFront; omega⟩
    | succ n ih =>
      obtain ⟨q,sorted,c,hc,splitID,old⟩ := ih
      obtain ⟨f,hf,fresh⟩ := sorted.next.cutAt z
      refine ⟨q.next,sorted.next,f,hf,fresh,?_⟩
      intro x src live
      have prev : ∃ i, i < q.n ∧ q.name i = x ∧ AtFront c p i := by
        cases src with
        | carry h => exact old x h (w.earlier (by omega) live)
        | expand h alive mem =>
          obtain ⟨i,hi,rfl,near⟩ := old _ h alive
          obtain ⟨acc,band⟩ := layout n q sorted
          exact offerFront sorted acc band hc splitID hi near width (simple _ _) mem
      obtain ⟨i,hi,rfl,near⟩ := prev
      obtain ⟨j,hj,eq⟩ := (q.back_spec i).mpr ⟨hi,live⟩
      exact ⟨j,hj,congrArg q.name eq,frontNext hf splitID fresh hj (eq.symm ▸ near)⟩
  obtain ⟨q,sorted,c,hc,splitID,rank⟩ := inv d
  have sub : xs ⊆ (List.range' (c-p) (2*p)).map q.name := by
    intro x hx
    obtain ⟨src,live⟩ := sources x hx
    have atSample : ∃ i, i < q.n ∧ q.name i = x ∧ AtFront c p i := by
      cases src with
      | carry h => exact rank x h live
      | expand h alive mem =>
        obtain ⟨i,hi,rfl,near⟩ := rank _ h alive
        obtain ⟨acc,band⟩ := layout d q sorted
        exact offerFront sorted acc band hc splitID hi near width (simple _ _) mem
    obtain ⟨i,_,eq,near⟩ := atSample
    refine List.mem_map.mpr ⟨i,List.mem_range'.mpr ⟨i-(c-p),?_,?_⟩,eq⟩ <;>
      unfold AtFront at near <;> (try simp) <;> omega
  simpa using nd.length_le_of_subset sub

/-- Arbitrary delays and overlapping batches cannot accumulate more than
two prefixes of live endpoints. -/
theorem exposureBound (s : Roster w side t) (ord : Sorted s) (anchor : side z)
    (positive : 0 < p) (width : 2*p ≤ r+1)
    (layout : ∀ d, ∀ q : Roster w side (t+d), Sorted q →
      Accurate q e ns ∧ covers (q.graph e) q.n r)
    (simple : ∀ u x, ¬ e u x x) (d : Nat) (xs : List Nat) (nd : xs.Nodup)
    (sources : ∀ x ∈ xs, Exposed w ns t z p r d x ∧ w.live (t+d) x) :
    xs.length ≤ 2*p := by
  apply samplingBound s ord anchor positive width layout simple d xs nd
  intro x hx
  obtain ⟨src,live⟩ := sources x hx
  exact ⟨src.carry,live⟩

end Mesh.Band.Roster
