import MeshProtocol.LayerHistory

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T d p : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id}

/-- Parent stalledStart. The terminal uninterrupted stretch, not an arbitrary
open (redundant opens need not start a stretch). -/
private theorem stretch {E : Execution (proto Id q) Δ} {x y : Id} {r : Nat}
    (link : E.linked r x y) :
    ∃ t ≤ r, ¬ E.linked t x y ∧ E.opened (t+1) x y ∧
      ∀ n, t < n → n ≤ r → E.linked n x y := by
  induction r with
  | zero => exact (E.no_links _ _ link).elim
  | succ r ih =>
    by_cases h : E.linked r x y
    · obtain ⟨t,l,g,o,w⟩ := ih h
      refine ⟨t,by omega,g,o,?_⟩
      intro n a c
      by_cases z : n ≤ r
      · exact w n a z
      exact (show r+1 = n by omega) ▸ link
    exact ⟨r,by omega,h,((E.link_next _ _ _).mp link).2.1.resolve_left h,
      fun n a c => (show r+1 = n by omega) ▸ link⟩

/-- The actual indexed dial in either direction, and the obstacle to an
older retry. Availability at the dial itself does not follow from finish. -/
def RecentStart (E : Execution (proto Id q) Δ) (r : Nat) (x y : Id) : Prop :=
  ∃ t s j, t < r ∧ r < t+1+Δ ∧ s < t+1 ∧ t+1 ≤ s+Δ ∧
    ¬ E.linked t x y ∧ (∀ n, t < n → n ≤ r → E.linked n x y) ∧
    (((E.actions s x)[j]? = some (.link y) ∧ E.finish x s j = some (t+1)) ∨
     ((E.actions s y)[j]? = some (.link x) ∧ E.finish y s j = some (t+1))) ∧
    ∀ u, u+Δ ≤ t → (∃ n, u ≤ n ∧ n ≤ t ∧ ¬ E.allowed n x y) ∨
      (y ∉ E.memory (u+1) x ∧ x ∉ E.memory (u+1) y)

/-- Parent movingSources. Every stalled crossing selected at the historical
loss needs an actual dial strictly later than r−2Δ. -/
theorem stalledStart (ok : Ready env H b) (lt : d < H) {r : Nat} {i x y : Id}
    (lo : p+Δ ≤ r) (hi : r ≤ d) (edge : Inside (env.run b) T r x y)
    (cx : Layer env b i p x) (blind : i ∉ (env.run b).memory (r+1) y) :
    RecentStart (env.run b) r x y := by
  let E := env.run b
  obtain ⟨t,l,g,o,w⟩ := stretch edge.2
  have tr : t < r := lt_of_le_of_ne l (fun eq => g (eq.symm ▸ edge.2))
  have late : r < t+1+Δ := by
    by_contra! h
    apply blind
    rcases cx with eq|m
    · subst x; exact (stored E (reverseLink E edge.2)).2
    exact retainID env (relayID env (retainID env m (show p ≤ r-Δ by omega))
      (fun n a c => w n (by omega) (by omega))) (by omega)
  obtain ⟨s,j,a,c,act⟩ := (E.opened_iff _ _ _).mp o
  refine ⟨t,s,j,tr,late,a,c,g,w,act.imp (fun z => ⟨z.1,z.2.1⟩) (fun z => ⟨z.1,z.2.1⟩),?_⟩
  intro u time
  by_cases av : ∀ n, u ≤ n → n ≤ t → E.allowed n x y
  · exact .inr ⟨fun m => g (enabled env m (ok u (by omega) x y) time av),
      fun m => g (reverseLink E (enabled env m (ok u (by omega) y x) time
        (fun n f h => E.allowed_symm (av n f h))))⟩
  push Not at av
  exact .inl av

variable {k n₀ a f pct : Nat} {W : Nat → Nat}

/-- Parent movingSources. Freeze one layer at p, not a different one for each
window. Each source interval is open at both ends. -/
theorem movingSource (adm : env.Admissible k T n₀ a f pct W)
    (ok : Ready env H b) (lt : d < H) (lo : d-T+Δ ≤ p)
    {w : Nat} (pw : p ≤ w) (hi : w+Δ+Δ+Δ ≤ d) (pos : 0 < Δ) {i j : Id}
    (bond : (env.run b).Bonded T d i j) (ne : i ≠ j)
    (blind : i ∉ (env.run b).memory (d-Δ+1) j)
    (prior : ∀ u v, (env.run b).Bonded T (w+Δ+Δ) u v → Path (Inside (env.run b) T (w+Δ+Δ)) u v)
    (stall : ∀ t ≤ d, w+Δ+Δ ≤ t → ∀ v, Past (env.run b) T d i t v →
      i ∈ (env.run b).memory (w+Δ+Δ+Δ+1) v → Layer env b i p v) :
    ∃ r x y s, w+Δ+Δ ≤ r ∧ r < w+Δ+Δ+Δ ∧ w < s ∧ s < r ∧
      Layer env b i p x ∧ ¬ Layer env b i p y ∧ Inside (env.run b) T r x y ∧
      ¬ (env.run b).allowed (r+1) x y ∧ (∃ c, (env.run b).Near r x c) ∧
      RecentStart (env.run b) r x y ∧
      (Action.link y ∈ (env.run b).actions s x ∨ Action.link x ∈ (env.run b).actions s y) ∧
      ((∃ n, w ≤ n ∧ n < r ∧ ¬ (env.run b).allowed n x y) ∨
        (y ∉ (env.run b).memory (w+1) x ∧ x ∉ (env.run b).memory (w+1) y)) := by
  have lift {v} : Layer env b i p v → Layer env b i w v :=
    fun g => g.imp_right (fun m => retainID env m pw)
  obtain ⟨r,x,y,l,h,past,e,c,n,no,cost,_,_⟩ := stalledCut (p := w) adm ok lt
    (by omega) hi pos bond ne blind prior (fun t a' g v z m => lift (stall t a' g v z m))
  have cx : Layer env b i p x := c.elim (fun eq => .inl eq) (fun m =>
    stall r (by omega) l x past (retainID env m (by omega)))
  have miss : i ∉ (env.run b).memory (r+1) y := fun m =>
    n (lift (stall r (by omega) l y (.peer past e.1) (retainID env m (by omega))))
  have start := stalledStart ok lt (by omega : p+Δ ≤ r) (by omega) e cx miss
  obtain ⟨t,s,j',tr,late,st,ts,_,_,act,old⟩ := start
  refine ⟨r,x,y,s,l,h,by omega,by omega,cx,fun z => n (lift z),e,no,cost,
    stalledStart ok lt (by omega : p+Δ ≤ r) (by omega) e cx miss,?_,?_⟩
  · exact act.imp (fun z => List.mem_iff_getElem?.mpr ⟨j',z.1⟩)
      (fun z => List.mem_iff_getElem?.mpr ⟨j',z.1⟩)
  rcases old w (by omega) with ⟨u,g,a',z⟩ | b'
  · exact .inl ⟨u,g,by omega,z⟩
  exact .inr b'

end Mesh.Replay
