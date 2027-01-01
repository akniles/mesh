import MeshProtocol.Flood
import MeshProtocol.Band

namespace Mesh.Band

/-- Ranks are analysis coordinates on one side. Only edges used by the
argument need be represented; the budget still sees the entire graph. -/
def fromBudget {Id : Type} {w : World Id} {edges : Nat → Id → Id → Prop}
    {W k t n m : Nat} {E : Graph} (pos : 0 < W) (budget : w.Budget edges W k)
    (name : Nat → Id) (distinct : ∀ i j, i < n → j < n → name i = name j → i = j)
    (live : ∀ i, i < n → w.live t (name i))
    (installed : ∀ i j, i < n → j < n → E (min i j) (max i j) → edges t (name i) (name j))
    (f : Nat → Nat) (bound : ∀ a, a < m → f a < n)
    (mono : ∀ a b, a < b → b < m → f a < f b)
    (complete : ∀ i, i < n → w.live (t+1) (name i) → ∃ j, j < m ∧ f j = i) :
    Wave E n m k where
  f := f
  bound := bound
  mono := mono
  charge := by
    intro a b d v ab hb gap hv adj
    obtain ⟨lost, size, pay⟩ := budget (name v) t
    let block := List.range' (f a+1) d
    let inside := (List.range' (a+1) (b-a-1)).map (fun j => name (f j))
    let self := if f a < v ∧ v ≤ f a+d then [name v] else []
    have endB := bound b hb
    have interval : ∀ i ∈ block, f a < i ∧ i ≤ f a+d := by
      intro i hi
      obtain ⟨j, hj, eq⟩ := List.mem_range'.mp hi
      simp only [Nat.one_mul] at eq
      omega
    have nodup : (block.map name).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (List.nodup_range' (s := f a+1) (n := d))
      intro i j hi hj ne eq
      have := interval i hi
      have := interval j hj
      exact ne (distinct i j (by omega) (by omega) eq)
    have sub : block.map name ⊆ inside ++ lost ++ self := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain ⟨lo, up⟩ := interval i hi
      have hin : i < n := by omega
      rw [List.mem_append, List.mem_append]
      by_cases same : i = v
      · subst i
        exact Or.inr (by simp [self, lo, up])
      left
      by_cases stays : w.live (t+1) (name i)
      · obtain ⟨j, hj, eq⟩ := complete i hin stays
        have aj : a < j := by
          by_cases h : j < a
          · have := mono j a h (by omega); omega
          by_cases e : j = a
          · subst j; omega
          omega
        have jb : j < b := by
          by_cases h : b < j
          · have := mono b j h hj; omega
          by_cases e : j = b
          · subst j; omega
          omega
        exact Or.inl (List.mem_map.mpr ⟨j, List.mem_range'.mpr
          ⟨j-a-1, by omega, by simp only [Nat.one_mul]; omega⟩, congrArg name eq⟩)
      exact Or.inr (pay t (by omega) (by omega) _ (live v hv)
        (installed v i hv hin (adj i lo up same)) (live i hin) stays)
    have count := nodup.length_le_of_subset sub
    simp only [List.length_append, List.length_map, List.length_range', block, inside, self] at count
    by_cases h : f a < v ∧ v ≤ f a+d <;> simp [h] at count ⊢ <;> omega

/-- A bridge relay must survive two transitions. A clique of 2k+1 candidates
alone can disappear in two waves when W = 1. Include one opposite endpoint
as an observer, not a candidate. The bridge construction must supply these
edges from its internal band and retained crossings, even during turnover. -/
theorem relaySurvives {Id : Type} {w : World Id} {edges : Nat → Id → Id → Prop}
    {W k t : Nat} (pos : 0 < W) (budget : w.Budget edges W k)
    (pool : List Id) (other : Id) (outside : other ∉ pool)
    (unique : pool.Nodup) (size : 2*k < pool.length)
    (online : ∀ x ∈ other :: pool, w.live t x)
    (clique : ∀ u, t ≤ u → u ≤ t+1 → ∀ x ∈ other :: pool, ∀ y ∈ other :: pool,
      x ≠ y → w.live u x → w.live u y → edges u x y) :
    ∃ b ∈ pool, w.live (t+2) b := by
  classical
  apply Classical.byContradiction
  intro none
  have gone : ∀ b ∈ pool, ¬ w.live (t+2) b := fun b hb h => none ⟨b,hb,h⟩
  have witness : ∃ v ∈ other :: pool, w.live (t+1) v ∧
      (v = other ∨ ¬ w.live (t+1) other) := by
    by_cases h : w.live (t+1) other
    · exact ⟨other, by simp, h, Or.inl rfl⟩
    obtain ⟨lost, cap, pay⟩ := budget other t
    by_cases some : ∃ v ∈ pool, w.live (t+1) v
    · obtain ⟨v,hv,lv⟩ := some
      exact ⟨v, by simp [hv], lv, Or.inr h⟩
    have sub : pool ⊆ lost := by
      intro b hb
      have m : b ∈ other :: pool := by simp [hb]
      have lo := online other (by simp)
      exact pay t (by omega) (by omega) b lo
        (clique t (by omega) (by omega) other (by simp) b m
          (fun eq => outside (eq.symm ▸ hb)) lo (online b m)) (online b m)
        (fun l => some ⟨b,hb,l⟩)
    have := unique.length_le_of_subset sub
    omega
  obtain ⟨v,hv,lv,choice⟩ := witness
  obtain ⟨first,c₁,p₁⟩ := budget v t
  obtain ⟨second,c₂,p₂⟩ := budget v (t+1)
  have sub : other :: pool ⊆ v :: (first ++ second) := by
    intro b hb
    rw [List.mem_cons, List.mem_append]
    by_cases eq : b = v
    · exact Or.inl eq
    right
    by_cases lb : w.live (t+1) b
    · have mem : b ∈ pool := (List.mem_cons.mp hb).resolve_left (by
        intro same
        subst b
        exact eq (choice.resolve_right (fun h => h lb)).symm)
      exact Or.inr (p₂ (t+1) (by omega) (by omega) b lv
        (clique (t+1) (by omega) (by omega) v hv b hb (Ne.symm eq) lv lb) lb (gone b mem))
    exact Or.inl (p₁ t (by omega) (by omega) b (online v hv)
      (clique t (by omega) (by omega) v hv b hb (Ne.symm eq) (online v hv) (online b hb))
      (online b hb) lb)
  have count := (List.nodup_cons.mpr ⟨outside, unique⟩).length_le_of_subset sub
  simp only [List.length_cons, List.length_append] at count
  omega

/-- A complete rectangle of crossing links can sustain both hops without
using any internal links for loss accounting. A short row or column works
when it already contains the intended surviving endpoint: for example,
when the frontier includes the entire small side. Only the chosen sender
needs its surviving crossings retained for the second transition. -/
theorem crossingHandoff {Id : Type} {w : World Id} {edges : Nat → Id → Id → Prop}
    {W k t : Nat} (pos : 0 < W) (budget : w.Budget edges W k)
    (senders relays : List Id) (distinct : senders.Nodup) (unique : relays.Nodup)
    (send : k < senders.length ∨ ∃ a ∈ senders, w.live (t+1) a)
    (forward : 2*k < relays.length ∨ ∃ b ∈ relays, w.live (t+2) b)
    (left : ∀ a ∈ senders, w.live t a) (right : ∀ b ∈ relays, w.live t b)
    (cross : ∀ a ∈ senders, ∀ b ∈ relays, edges t a b ∧ edges t b a)
    (keep : ∀ a ∈ senders, ∀ b ∈ relays, w.live (t+1) a → w.live (t+1) b →
      edges t a b → edges (t+1) a b) :
    ∃ a ∈ senders, ∃ b ∈ relays, w.live (t+1) a ∧ w.live (t+2) b ∧
      edges t a b ∧ edges t b a := by
  classical
  have sender : ∃ a ∈ senders, w.live (t+1) a := by
    rcases send with many | done
    · have nonempty : ∃ b, b ∈ relays := by
        rcases forward with big | ⟨b,hb,_⟩
        · cases relays with
          | nil => simp at big
          | cons b bs => exact ⟨b, by simp⟩
        · exact ⟨b,hb⟩
      obtain ⟨b,hb⟩ := nonempty
      obtain ⟨lost, cap, pay⟩ := budget b t
      apply Classical.byContradiction
      intro none
      have sub : senders ⊆ lost := fun a ha => pay t (by omega) (by omega) a
        (right b hb) (cross a ha b hb).2 (left a ha) (fun h => none ⟨a,ha,h⟩)
      have := distinct.length_le_of_subset sub
      omega
    · exact done
  obtain ⟨a,ha,la⟩ := sender
  have relay : ∃ b ∈ relays, w.live (t+2) b := by
    rcases forward with many | done
    · obtain ⟨first,c₁,p₁⟩ := budget a t
      obtain ⟨second,c₂,p₂⟩ := budget a (t+1)
      apply Classical.byContradiction
      intro none
      have sub : relays ⊆ first ++ second := by
        intro b hb
        rw [List.mem_append]
        have old := (cross a ha b hb).1
        by_cases lb : w.live (t+1) b
        · exact Or.inr (p₂ (t+1) (by omega) (by omega) b la (keep a ha b hb la lb old)
            lb (fun h => none ⟨b,hb,h⟩))
        exact Or.inl (p₁ t (by omega) (by omega) b (left a ha) old (right b hb) lb)
      have := unique.length_le_of_subset sub
      rw [List.length_append] at this
      omega
    · exact done
  obtain ⟨b,hb,lb⟩ := relay
  exact ⟨a,ha,b,hb,la,lb,cross a ha b hb⟩

/-- For each endpoint use only its own half of the ID order, nearest to
    the cut first. Even if that half is short, the endpoint itself witnesses
    survival. No balance between the two halves or networks is required. -/
theorem prefixHandoff {Id : Type} {w : World Id} {edges : Nat → Id → Id → Prop}
    {W k t : Nat} (pos : 0 < W) (budget : w.Budget edges W k)
    {xs ys : List Id} (dx : xs.Nodup) (dy : ys.Nodup)
    {x y : Id} (mx : x ∈ xs) (my : y ∈ ys)
    (lx : w.live (t+3) x) (ly : w.live (t+3) y)
    (left : ∀ a ∈ xs, w.live t a) (right : ∀ b ∈ ys, w.live t b)
    (cross : ∀ a ∈ xs.take (2*k+1), ∀ b ∈ ys.take (2*k+1), edges t a b ∧ edges t b a)
    (keep : ∀ a ∈ xs.take (2*k+1), ∀ b ∈ ys.take (2*k+1), w.live (t+1) a →
      w.live (t+1) b → edges t a b → edges (t+1) a b) :
    ∃ a ∈ xs.take (2*k+1), ∃ b ∈ ys.take (2*k+1), w.live (t+1) a ∧ w.live (t+2) b ∧
      edges t a b ∧ edges t b a := by
  refine crossingHandoff pos budget _ _ (dx.sublist (List.take_sublist _ _))
    (dy.sublist (List.take_sublist _ _)) ?_ ?_
    (fun a ha => left a (List.mem_of_mem_take ha))
    (fun b hb => right b (List.mem_of_mem_take hb)) cross keep
  · by_cases h : xs.length ≤ 2*k+1
    · rw [List.take_of_length_le h]
      exact Or.inr ⟨x,mx,w.earlier (by omega) lx⟩
    left; rw [List.length_take]; omega
  · by_cases h : ys.length ≤ 2*k+1
    · rw [List.take_of_length_le h]
      exact Or.inr ⟨y,my,w.earlier (by omega) ly⟩
    left; rw [List.length_take]; omega

/-- Track one half of a moving frontier backwards through a departure wave.
    Only the old prefix needs a common observer. It can be a member of the
    prefix and may leave in this wave: in that case its own loss costs one
    extra slot. Internal band links, not the future bridge, must supply the
    observation when the prefix extends beyond the old crossing rectangle. -/
theorem prefixDrift {Id : Type} {w : World Id} {edges : Nat → Id → Id → Prop}
    {W k t q : Nat} (pos : 0 < W) (budget : w.Budget edges W k)
    {xs : List Id} (distinct : xs.Nodup) (live : ∀ a ∈ xs, w.live t a)
    (stay : Id → Bool) (exactStay : ∀ a ∈ xs, stay a = true ↔ w.live (t+1) a)
    {v : Id} (observer : w.live t v)
    (watch : ∀ a ∈ xs.take (q+k+1), a ≠ v → edges t v a) :
    (xs.filter stay).take q ⊆ xs.take (q+k+1) := by
  by_cases short : xs.length ≤ q+k+1
  · rw [List.take_of_length_le short]
    exact fun _ h => (List.mem_filter.mp (List.mem_of_mem_take h)).1
  let block := xs.take (q+k+1)
  obtain ⟨lost,cap,pay⟩ := budget v t
  have sub : block ⊆ block.filter stay ++ v :: lost := by
    intro a ha
    have mem := List.mem_of_mem_take ha
    rw [List.mem_append, List.mem_cons]
    by_cases h : w.live (t+1) a
    · exact Or.inl (List.mem_filter.mpr ⟨ha,(exactStay a mem).mpr h⟩)
    by_cases eq : a = v
    · exact Or.inr (Or.inl eq)
    exact Or.inr (Or.inr (pay t (by omega) (by omega) a observer (watch a ha eq) (live a mem) h))
  have count := (distinct.sublist (List.take_sublist _ _)).length_le_of_subset sub
  have enough : q ≤ (block.filter stay).length := by
    change block.length ≤ (block.filter stay ++ v :: lost).length at count
    rw [List.length_append, List.length_cons] at count
    have size : block.length = q+k+1 := by unfold block; rw [List.length_take]; omega
    omega
  conv => lhs; rw [← List.take_append_drop (q+k+1) xs, List.filter_append,
    List.take_append_of_le_length enough]
  exact fun _ h => (List.mem_filter.mp (List.mem_of_mem_take h)).1

end Mesh.Band
