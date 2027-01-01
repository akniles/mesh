import MeshProtocol.Labels
import MeshProtocol.Exposure

namespace Mesh.Band.Roster

variable {w : World Nat} {t p r : Nat} {g : Nat → Bool} {z : Bool → Nat}
  {e contact : Nat → Nat → Nat → Prop} {ns calls : Nat → Nat → List Nat}

/-- The anchor is indexed by the original network, not the current caller. -/
def Seen (w : World Nat) (ns : Nat → Nat → List Nat) (g : Nat → Bool)
    (z : Bool → Nat) (t p r d x : Nat) := Exposed w ns t (z (g x)) p r d x

/-- Start when internal labels are accurate, with no pending bridge work.
The edge premise is the necessary direction of bridgeStep after startup.
The filters must restrict actual sends, not just guarantee inclusion of
some useful targets. No survival condition is imposed on a mailed ID. -/
theorem BridgeMail.sources (m : BridgeMail w e contact ns calls g t)
    (empty : ∀ x y, w.live t x → y ∉ m.relay t x ∧ y ∉ m.ready t x ∧ y ∉ calls t x ∧
      (w.live t y → g x ≠ g y → ¬ e t x y))
    (intro : ∀ u ≥ t, ∀ a b, contact u a b → a = z (g a) ∧ b = z (g b))
    (foreign : ∀ u ≥ t, ∀ a b, w.live u a → w.live u b → e u a b → b ∉ ns u a → g a ≠ g b)
    (send : ∀ u ≥ t, ∀ a b y, w.live u a → m.offer u a b y →
      g y = g a ∧ y ∈ Mesh.Band.Roster.offer (z (g a)) p (a :: packet r a (ns u a)))
    (share : ∀ u ≥ t, ∀ b x y, w.live u b → m.share u b x y →
      g x = g b ∧ x ∈ Mesh.Band.Roster.offer (z (g b)) p (b :: packet r b (ns u b)))
    (step : ∀ u ≥ t, ∀ x y, w.live (u+1) x → w.live (u+1) y → g x ≠ g y → e (u+1) x y →
      e u x y ∨ y ∈ calls u x ∨ x ∈ calls u y) (d : Nat) :
    ∀ x y, w.live (t+d) x →
      (y ∈ m.relay (t+d) x ∨ y ∈ m.ready (t+d) x ∨ y ∈ calls (t+d) x ∨
        (w.live (t+d) y ∧ g x ≠ g y ∧ e (t+d) x y)) →
      Seen w ns g z t p r d x ∧ Seen w ns g z t p r d y := by
  have seed : ∀ n a, a = z (g a) → Seen w ns g z t p r n a := by
    intro n a eq
    induction n with
    | zero => unfold Seen; rw [← eq]; exact .anchor
    | succ _ ih => exact Exposed.carry ih
  induction d with
  | zero =>
    intro x y lx h
    obtain ⟨a,b,c,f⟩ := empty x y lx
    rcases h with h|h|h|⟨l,n,h⟩
    · exact False.elim (a h)
    · exact False.elim (b h)
    · exact False.elim (c h)
    · exact False.elim (f l n h)
  | succ d ih =>
    intro x y lx h
    have old : w.live (t+d) x := w.earlier (by omega) lx
    have forwarded : y ∈ m.ready (t+d+1) x →
        Seen w ns g z t p r (d+1) x ∧ Seen w ns g z t p r (d+1) y := by
      intro hy
      obtain ⟨b,lb,msg,_,ok⟩ := (m.forward (t+d) (by omega) x y lx).mp hy
      have live : w.live (t+d) b := w.earlier (by omega) lb
      obtain ⟨sb,sy⟩ := ih b y live (.inl msg)
      obtain ⟨eq,mem⟩ := share _ (by omega) b x y live ok
      refine ⟨?_,Exposed.carry sy⟩
      unfold Seen
      rw [eq]
      exact .expand sb live mem
    rcases h with h|h|h|⟨ly,diff,edge⟩
    · obtain ⟨a,la,hop,_,ok⟩ := (m.receive (t+d) (by omega) x y lx).mp h
      have live : w.live (t+d) a := w.earlier (by omega) la
      have pair : Seen w ns g z t p r d a ∧ Seen w ns g z t p r d x := by
        rcases hop with link|⟨ax,_,out⟩
        · obtain ⟨sa,sx⟩ := intro _ (by omega) a x link
          exact ⟨seed d a sa,seed d x sx⟩
        · exact ih a x live (.inr (.inr (.inr ⟨old,foreign _ (by omega) a x live old ax out,ax⟩)))
      obtain ⟨eq,mem⟩ := send _ (by omega) a x y live ok
      refine ⟨Exposed.carry pair.2,?_⟩
      unfold Seen
      rw [eq]
      exact .expand pair.1 live mem
    · exact forwarded h
    · exact forwarded (m.select _ (by omega) x y lx h)
    · have prev : w.live (t+d) y := w.earlier (by omega) ly
      have pair : Seen w ns g z t p r d x ∧ Seen w ns g z t p r d y := by
        rcases step (t+d) (by omega) x y lx ly diff edge with h|h|h
        · exact ih x y old (.inr (.inr (.inr ⟨prev,diff,h⟩)))
        · exact ih x y old (.inr (.inr (.inl h)))
        · exact (ih y x prev (.inr (.inr (.inl h)))).symm
      exact ⟨Exposed.carry pair.1,Exposed.carry pair.2⟩

/-- Count distinct targets across any batch of callers towards one side.
Use sources at receipt, not at call time: even failed attempts cost work.
The list must be deduplicated to turn this into a per-caller attempt bound. -/
theorem BridgeMail.targetBound (m : BridgeMail w e contact ns calls g t)
    (b : Bool) (s : Roster w (fun x => g x = b) t) (ord : Sorted s)
    (anchor : g (z b) = b) (positive : 0 < p) (width : 2*p ≤ r+1)
    (layout : ∀ d, ∀ q : Roster w (fun x => g x = b) (t+d), Sorted q →
      Accurate q e ns ∧ covers (q.graph e) q.n r)
    (simple : ∀ u x, ¬ e u x x) (d : Nat)
    (listedLive : ∀ a y, w.live (t+d) a → y ∈ ns (t+d) a → w.live (t+d) y)
    (receipt : ∀ a y, w.live (t+d+1) a → y ∈ m.relay (t+d+1) a →
      Seen w ns g z t p r (d+1) y)
    (xs : List Nat) (nd : xs.Nodup)
    (batch : ∀ y ∈ xs, g y = b ∧ ∃ x, w.live (t+d+2) x ∧ y ∈ calls (t+d+2) x) :
    xs.length ≤ 2*p := by
  apply samplingBound s ord anchor positive width layout simple d xs nd
  intro y hy
  obtain ⟨eq,x,lx,call⟩ := batch y hy
  have ready := m.select _ (by omega) x y lx call
  obtain ⟨a,la,msg,_⟩ := (m.forward (t+d+1) (by omega) x y lx).mp ready
  have old : w.live (t+d+1) a := w.earlier (by omega) la
  have src := receipt a y old msg
  unfold Seen at src
  rw [eq] at src
  refine ⟨src,?_⟩
  obtain ⟨u,lu,_,mem,_⟩ := (m.receive (t+d) (by omega) a y old).mp msg
  have live : w.live (t+d) u := w.earlier (by omega) lu
  rcases mem with rfl|h
  · exact live
  · exact listedLive u y live h

/-- One pool pays for both incoming bridge calls and retained links.
Count a peer only once even if it both calls and stays linked. A per-target
call count follows when each sender dials a given ID at most once per round.
The target need not survive the transition, or even be online for an attempt. -/
theorem bridgePartners (b : Bool) (s : Roster w (fun x => g x = b) t) (ord : Sorted s)
    (anchor : g (z b) = b) (positive : 0 < p) (width : 2*p ≤ r+1)
    (layout : ∀ d, ∀ q : Roster w (fun x => g x = b) (t+d), Sorted q →
      Accurate q e ns ∧ covers (q.graph e) q.n r)
    (simple : ∀ u x, ¬ e u x x) (d : Nat)
    (src : ∀ x y, w.live (t+d) x → (y ∈ calls (t+d) x ∨
      (w.live (t+d) y ∧ g x ≠ g y ∧ e (t+d) x y)) → Seen w ns g z t p r d x)
    (xs : List Nat) (nd : xs.Nodup)
    (batch : ∀ x ∈ xs, g x = b ∧ w.live (t+d) x ∧ ∃ y, y ∈ calls (t+d) x ∨
      (w.live (t+d) y ∧ g x ≠ g y ∧ e (t+d) x y)) : xs.length ≤ 2*p := by
  apply exposureBound s ord anchor positive width layout simple d xs nd
  intro x hx
  obtain ⟨eq,lx,y,h⟩ := batch x hx
  have seen := src x y lx h
  unfold Seen at seen
  rw [eq] at seen
  exact ⟨seen,lx⟩

end Mesh.Band.Roster
