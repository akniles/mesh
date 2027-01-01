import MeshProtocol.Mixed
namespace Mesh.Replay
open Execution Flood Algorithm
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (E : Execution (proto Id q) Δ)

private theorem positions {α : Type} (p : α → Bool) (t : Nat) (l : List α) (a : Nat) :
    ∃ L : List (Option (Nat × Nat)), L.Nodup ∧ L.length = l.countP p ∧
      ∀ z ∈ L, ∃ i x, l[i]? = some x ∧ p x = true ∧ z = some (t,a+i) := by
  induction l generalizing a with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨L,nd,len,mem⟩ := ih (a+1)
    have tail : ∀ z ∈ L, ∃ i y, (x::xs)[i]? = some y ∧ p y = true ∧ z = some (t,a+i) := by
      intro z hz
      obtain ⟨i,y,h,e,rfl⟩ := mem z hz
      exact ⟨i+1,y,by simpa using h,e,by simp; omega⟩
    by_cases h : p x = true
    · refine ⟨some (t,a)::L,List.nodup_cons.mpr ⟨?_,nd⟩,by simp [h,len],?_⟩
      · intro hz
        obtain ⟨i,_,_,_,e⟩ := mem _ hz
        simp at e
        omega
      intro z hz
      rcases List.mem_cons.mp hz with rfl | m
      · exact ⟨0,x,rfl,h,rfl⟩
      exact tail z m
    exact ⟨L,nd,by simp [h,len],tail⟩

theorem stateSafe (t : Nat) (v : Id) : (E.memory (t+1) v).Nodup ∧
    ∀ x ∈ E.memory (t+1) v, E.Knows t v x := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have old : (E.memory t v).Nodup ∧ ∀ x ∈ E.memory t v, E.Knows t v x := by
      cases t with
      | zero => simp [E.start,proto,Flood.proto]
      | succ t =>
        have h := ih t (by omega)
        exact ⟨h.1,fun x hx => .remembers (h.2 x hx) hx⟩
    by_cases on : E.online t v
    · have h := congrArg Prod.fst (E.runs on)
      dsimp only [proto] at h
      rw [h]
      refine ⟨List.nodup_dedup _,?_⟩
      intro x hx
      rcases List.mem_append.mp (List.mem_dedup.mp hx) with a | b
      · exact old.2 x a
      obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp b
      cases e with
      | woke => simp [learn] at hx
      | contact u => simp [learn] at hx; subst x; exact .contact he
      | linked u => simp [learn] at hx; subst x; exact .linked he
      | received u m =>
        simp [learn] at hx
        rcases hx with rfl | rfl
        · exact .sender he
        exact .message he (by simp [proto,Flood.proto])
    rw [(E.sleeps on).1]
    exact old

theorem subsetEmit (t : Nat) (v : Id) : List.Sublist (E.actions t v) (emit (E.memory (t+1) v)) := by
  by_cases on : E.online t v
  · have f := congrArg Prod.fst (E.runs on)
    have g := congrArg Prod.snd (E.runs on)
    dsimp only [proto] at f g
    rw [g,← f]
    exact List.filter_sublist
  simp [(E.sleeps on).2]

theorem noGuess : E.NoGuessing := by
  intro t v
  have sub := (subsetEmit E t v).subset
  constructor
  · intro u h
    have m := sub h
    simp [emit] at m
    exact (stateSafe E t v).2 u m
  intro u m h w hw
  have i := sub h
  simp [emit] at i
  simp [proto,Flood.proto] at hw
  subst w
  exact (stateSafe E t v).2 m (by grind)

private theorem sumBound {α : Type} (l : List α) (f : α → Nat) (n : Nat)
    (h : ∀ x ∈ l, f x ≤ n) : (l.map f).sum ≤ l.length * n := by
  have b := List.sum_le_length_nsmul (l.map f) n (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact h y hy)
  simpa using b

def burst (B : Nat) := B * (B+1)
def traffic (B H : Nat) := burst B + B * (H * burst B)

variable {T k H : Nat}
theorem reserve (few : E.FewChanges k T) (pos : 0 < T) {t : Nat} (lt : t < H) (v : Id) :
    (E.memory (t+1) v).length ≤ budget k H := by
  have h := stateSafe E t v
  exact (h.1.length_le_of_subset (fun x hx => E.coneLater
    ((E.coneSafety (noGuess E) t).2 v x (h.2 x hx)) lt.le)).trans (E.coneBound few pos H v)

theorem actionBound (few : E.FewChanges k T) (pos : 0 < T) {t : Nat} (lt : t < H) (v : Id) :
    (E.actions t v).length ≤ burst (budget k H) := by
  have b := reserve E few pos lt v
  apply (subsetEmit E t v).length_le.trans
  rw [emit,List.length_flatMap]
  exact (sumBound _ _ (budget k H+1) (fun _ _ => by simp; omega)).trans
    (Nat.mul_le_mul_right _ b)

/-- One arrival index per source action. The converse (distinct sources
per index) is not needed for this upper bound. -/
theorem packetBound (few : E.FewChanges k T) (pos : 0 < T) {t : Nat} (lt : t < H) (v : Id) :
    E.packets t v ≤ traffic (budget k H) H := by
  unfold packets traffic
  apply Nat.add_le_add (List.countP_le_length.trans (actionBound E few pos lt v))
  let p : Event Id Id → Bool := fun | .received _ _ => true | _ => false
  obtain ⟨L,nd,len,mem⟩ := positions p t (E.events t v) 0
  let sources := (E.cone H v) ×ˢ ((List.range H) ×ˢ (List.range (burst (budget k H))))
  let pool := sources.map fun z => E.arrival z.1 z.2.1 z.2.2
  have useP : ∀ f : Event Id Id → Bool, f = p → (E.events t v).countP f = (E.events t v).countP p := by
    intro f h; rw [h]
  refine le_trans (le_of_eq (useP _ (by funext e; cases e <;> rfl))) ?_
  rw [← len]
  suffices sub : L ⊆ pool by
    apply (nd.length_le_of_subset sub).trans
    simp only [pool,sources,List.length_map,List.length_product,List.length_range]
    exact Nat.mul_le_mul_right _ (E.coneBound few pos H v)
  intro z hz
  obtain ⟨j,e,h,a,rfl⟩ := mem z hz
  cases e with
  | received u m =>
    obtain ⟨s,i,l,_,link,_,act,arr⟩ := (E.received_sent _ _ _ _ _).mp h
    have peer := E.coneLater (E.coneSym ((E.coneSafety (noGuess E) s).1 u v link)) (l.trans lt).le
    have idx := (List.getElem?_eq_some_iff.mp act).choose
    refine List.mem_map.mpr ⟨(u,s,i),?_,by simpa using arr⟩
    have bound := idx.trans_le (actionBound E few pos (l.trans lt) u)
    simp [sources,peer,l.trans lt,bound]
  | _ => simp [p] at a

theorem reverseLink {t : Nat} {u v : Id} (h : E.linked t u v) : E.linked t v u := by
  induction t with
  | zero => exact (E.no_links _ _ h).elim
  | succ t ih =>
    obtain ⟨av,old,a,b⟩ := (E.link_next _ _ _).mp h
    refine (E.link_next _ _ _).mpr ⟨E.allowed_symm av,?_,b,a⟩
    rcases old with l | o
    · exact .inl (ih l)
    obtain ⟨s,i,l,r,p⟩ := (E.opened_iff _ _ _).mp o
    exact .inr ((E.opened_iff _ _ _).mpr ⟨s,i,l,r,p.symm⟩)

theorem stored {t : Nat} {u v : Id} (h : E.linked t v u) :
    (u ∈ E.memory t v ∨ .linked u ∈ E.events t v) ∧ u ∈ E.memory (t+1) v := by
  induction t with
  | zero => exact (E.no_links _ _ h).elim
  | succ t ih =>
    have on := (E.allowed_online ((E.link_next _ _ _).mp h).1).1
    have f := congrArg Prod.fst (E.runs on)
    dsimp only [proto] at f
    rw [f]
    by_cases old : E.linked t v u
    · exact ⟨.inl (ih old).2,List.mem_dedup.mpr (List.mem_append.mpr (.inl (ih old).2))⟩
    have e := (E.told_linked t v u).mpr ⟨reverseLink E h,fun p => old (reverseLink E p)⟩
    exact ⟨.inr e,List.mem_dedup.mpr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,e,by simp [learn]⟩)))⟩

private theorem sizeCode (c : FixedCode Id) (l : List Id) :
    (Flood.encode c l).length = (c.width+1)*l.length := by
  induction l with
  | nil => simp [Flood.encode]
  | cons x xs ih => simp only [Flood.encode,List.length_cons,List.length_append,c.length_enc,ih,Nat.mul_succ]; omega

def price (k H T : Nat) (quiet settle distance : Nat → Nat) : Price where
  view := budget k H
  memory := fun _ => budget k H
  packet := 1
  peak := fun _ => traffic (budget k H) H
  window := fun _ => T * traffic (budget k H) H
  quiet := quiet
  settle := settle
  distance := distance

theorem limits (few : E.FewChanges k T) (pos : 0 < T) (H : Nat)
    (quiet settle distance : Nat → Nat) :
    E.NoGuessing ∧ E.WithinLimits (wordBits Id H) T H (price k H T quiet settle distance) := by
  refine ⟨noGuess E,?_⟩
  intro n t v lt _
  have size : (E.memory t v).length ≤ budget k H := by
    cases t with
    | zero => simp [E.start,proto,Flood.proto]
    | succ t => exact reserve E few pos (by omega) v
  have width : (idCode Id).width+1 ≤ wordBits Id H := by
    change Nat.clog 2 (Fintype.card Id)+1 ≤ Nat.clog 2 (Fintype.card Id)+Nat.log2 H+1
    omega
  refine ⟨size.trans (Nat.le_mul_of_pos_right _ (by omega)),fun _ l => (stored E l).1,?_,?_,
    packetBound E few pos lt v,?_⟩
  · change (Flood.encode (idCode Id) (E.memory t v)).length ≤ wordBits Id H * budget k H
    rw [sizeCode]
    exact Nat.mul_le_mul width size
  · change (idCode Id).width ≤ wordBits Id H * 1
    omega
  intro start
  unfold packetsInWindow
  apply (sumBound _ _ (traffic (budget k H) H) ?_).trans
  · simp [price]
  intro i hi
  have l := List.mem_range.mp hi
  exact packetBound E few pos (by omega) v

end Mesh.Replay
