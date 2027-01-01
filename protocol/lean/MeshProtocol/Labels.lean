import MeshProtocol.Packets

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

end Mesh.Band.Roster