import MeshProtocol.RunSafety
import MeshProtocol.Cone

namespace Mesh.Algorithm.Space
open Execution
set_option linter.unusedSectionVars false
variable {Id : Type} [DecidableEq Id] {p : Params} {n d : Nat}

def Unique (a : Table Id n d) : Prop := ∀ i j x y,
  a i = some x → a j = some y → x.id = y.id → i = j

theorem mapped {a : Table Id n d} (h : Unique a) (g) : Unique (a.update g) := by
  intro i j x y ix jy eq
  simp only [Table.update, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ix jy
  obtain ⟨e,he,_,_,rfl⟩ := ix
  obtain ⟨f,hf,_,_,rfl⟩ := jy
  exact h i j e f he hf eq

theorem inserted {a b : Table Id n d} {e : Entry Id d} (h : Unique a)
    (fresh : e.id ∉ a.ids) (add : a.add e = some b) : Unique b := by
  obtain ⟨k,_,rfl⟩ := Option.map_eq_some_iff.mp add
  intro i j x y ix jy eq
  by_cases ik : i = k
  · subst i; simp at ix; subst x
    by_cases jk : j = k
    · exact jk.symm
    rw [Function.update_of_ne jk] at jy
    exact (fresh (Table.mem_ids.mpr ⟨j,y,jy,eq.symm⟩)).elim
  rw [Function.update_of_ne ik] at ix
  by_cases jk : j = k
  · subst j; simp at jy; subst y
    exact (fresh (Table.mem_ids.mpr ⟨i,x,ix,eq⟩)).elim
  rw [Function.update_of_ne jk] at jy
  exact h i j x y ix jy eq

theorem room {a : Table Id n d} (h : Unique a) (xs : List Id)
    (sub : ∀ u ∈ a.ids, u ∈ xs) (cap : xs.length < n) : ∃ i, a i = none := by
  by_contra no
  have full : ∀ i, ∃ e, a i = some e := by
    intro i; cases hi : a i with
    | none => exact (no ⟨i,hi⟩).elim
    | some e => exact ⟨e,rfl⟩
  choose f hf using full
  let g : Fin n → ↥xs.toFinset := fun i => ⟨(f i).id,List.mem_toFinset.mpr
    (sub _ (Table.mem_ids.mpr ⟨i,f i,hf i,rfl⟩))⟩
  have inj : Function.Injective g := fun i j he => h i j _ _ (hf i) (hf j) (congrArg Subtype.val he)
  have le := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin,Fintype.card_coe] at le
  exact (Nat.not_lt_of_ge (le.trans (List.toFinset_card_le xs))) cap

abbrev U (m : Mem Id p) := Unique m.links

theorem fold {α : Type} {f : α → Mem Id p → Out Id p}
    (hf : ∀ x m, U m → U (f x m).1) (xs : List α) (m) (h : U m) : U (runAll f xs m).1 := by
  induction xs generalizing m with
  | nil => exact h
  | cons x xs ih => exact ih _ (hf x m h)

theorem event (e : Event Id (Msg Id p)) (m : Mem Id p) (h : U m) : U (onEvent m e).1 := by
  cases e with
  | woke | contact => exact h
  | linked u =>
    simp only [onEvent,onLinked]
    split
    · exact h
    next fresh =>
      split
      next t ht => exact inserted h (fun hu => fresh (List.mem_append.mpr (.inr hu))) ht
      next => split <;> exact h
  | received u msg =>
    have ht : U (m.touch u) := mapped h _
    cases msg <;> simp only [onEvent,onReceived,onMessage]
    · split <;> exact ht
    · split
      · apply fold _ _ _ ht
        intro x z hz; unfold adopt; split
        · exact hz
        split <;> exact hz
      exact ht
    · exact ht
    · split <;> exact ht
    · exact ht

theorem walker (bits) (w : Nat × Id × Fin (p.R+1)) (m : Mem Id p) (h : U m) :
    U (forwardAt bits m w).1 := by
  unfold forwardAt forwardWalk
  split
  · exact h
  dsimp only
  split
  · split <;> exact h
  split
  · exact h
  next fresh =>
    split
    next t ht => exact inserted h (fun hu => fresh (.inr (List.mem_append.mpr (.inr hu)))) ht
    exact h

theorem stepU (bits evs) (m : Mem Id p) (h : U m) : U (step p m evs bits).1 := by
  have hr : ∀ i (z : Mem Id p), U z → U (refreshSlot bits i z).1 := by
    intro i z hz; unfold refreshSlot; split
    · split <;> exact hz
    exact hz
  have hl : ∀ i (z : Mem Id p), U z → U (launchSlot bits i z).1 := by
    intro i z hz; unfold launchSlot; split
    · split <;> exact hz
    exact hz
  simp only [step,Out.then,housekeeping,U,Table.aged]
  apply mapped
  exact fold hl _ _ (fold hr _ _ (fold (walker bits) _ _ (fold event _ m h)))

variable [Fintype Id] {Δ k T H : Nat} (E : Execution (protocol (Id := Id) p) Δ)

theorem runU (t : Nat) (v : Id) : U (E.memory t v) := by
  induction t with
  | zero =>
    rw [E.start]; intro i j x y h; contradiction
  | succ t ih =>
    by_cases on : E.online t v
    · have eq := congrArg Prod.fst (E.runs on)
      dsimp only at eq
      rw [eq]
      exact stepU (E.bits t v) (E.events t v) _ ih
    rw [(E.sleeps on).1]; exact ih

theorem before (t : Nat) (v : Id) : Good (E.Knows t v) v (E.memory t v) := by
  cases t with
  | zero =>
    rw [E.start]; refine ⟨rfl,?_,?_⟩ <;> intro u hu <;>
      obtain ⟨i,e,h,_⟩ := Table.mem_ids.mp hu <;> contradiction
  | succ t =>
    have h := (runSafe E t v).good
    exact ⟨h.me_eq,fun u hu => .remembers (h.slots u hu) (List.mem_append.mpr (.inl hu)),
      fun u hu => .remembers (h.links u hu) (List.mem_append.mpr (.inr hu))⟩

theorem inputs (t : Nat) (v : Id) : ∀ e ∈ E.events t v, ∀ u ∈ eventIds e, E.Knows t v u := by
  intro e he u hu
  cases e with
  | woke => simp [eventIds] at hu
  | contact x => simp [eventIds] at hu; subst u; exact .contact he
  | linked x => simp [eventIds] at hu; subst u; exact .linked he
  | received x m => exact .message he hu

theorem vacancy (few : E.FewChanges k T) (pos : 0 < T) (cap : budget k H < p.linkCap)
    {t : Nat} {v : Id} (le : t ≤ H) {m : Mem Id p} (h : U m) (g : Good (E.Knows t v) v m) :
    ∃ i, m.links i = none := by
  apply room h (E.cone H v) _ (lt_of_le_of_lt (E.coneBound few pos H v) cap)
  exact fun u hu => E.coneLater ((E.coneSafety (noGuessing E) t).2 v u (g.links u hu)) le

/-- Any event prefix, followed by any subcollection of actual walker jobs. -/
theorem prefixRoom (few : E.FewChanges k T) (pos : 0 < T) (cap : budget k H < p.linkCap)
    {t : Nat} (v : Id) (le : t ≤ H) (xs : List (Event Id (Msg Id p))) (sub : xs ⊆ E.events t v)
    (ws : List (Nat × Id × Fin (p.R+1))) (jobs : ∀ w ∈ ws, w.2 ∈ walkers (E.events t v)) :
    let m := (runAll (fun e z => onEvent z e) xs (E.memory t v)).1
    ∃ i, (runAll (fun w z => forwardAt (E.bits t v) z w) ws m).1.links i = none := by
  apply vacancy E few pos cap (v := v) le
  · exact fold (walker _) _ _ (fold event _ _ (runU E t v))
  · have g := (Safe.runAll (f := fun e z => onEvent z e) (xs := xs)
      (fun e he _ h => onEvent_safe (inputs E t v e (sub he)) h) _ (before E t v)).good
    exact (Safe.runAll (xs := ws) (f := fun w z => forwardAt (E.bits t v) z w)
      (fun w hw _ h => forwardWalk_safe (walkers_safe (inputs E t v) w.2 (jobs w hw)) h) _ g).good

end Mesh.Algorithm.Space
