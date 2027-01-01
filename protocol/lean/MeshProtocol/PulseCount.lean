import MeshProtocol.LayerHistory

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ T r k p : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id}

/-- Parent pulseCount. A single charge can cover at most one start. -/
private theorem byCharge {α β : Type} {P : α → Prop} {Q : β → Prop}
    (bound : AtMost k Q) (R : α → β → Prop)
    (pick : ∀ x, P x → ∃ y, Q y ∧ R x y)
    (unique : ∀ x z y, R x y → R z y → x = z) : AtMost k P := by
  intro L nd all
  have build : ∃ M : List β, M.Nodup ∧ M.length = L.length ∧
      ∀ y ∈ M, Q y ∧ ∃ x ∈ L, R x y := by
    induction L with
    | nil => exact ⟨[],by simp⟩
    | cons x L ih =>
      obtain ⟨nx,nl⟩ := List.nodup_cons.mp nd
      obtain ⟨M,nm,len,cover⟩ := ih nl (fun z hz => all z (List.mem_cons_of_mem _ hz))
      obtain ⟨y,h,g⟩ := pick x (all _ (by simp))
      refine ⟨y::M,List.nodup_cons.mpr ⟨?_,nm⟩,by simp [len],?_⟩
      · intro m
        obtain ⟨z,mz,w⟩ := (cover y m).2
        exact nx (unique z x y w g ▸ mz)
      intro a ma
      rcases List.mem_cons.mp ma with eq|m
      · subst a; exact ⟨h,x,by simp,g⟩
      obtain ⟨ha,z,mz,w⟩ := cover a m
      exact ⟨ha,z,List.mem_cons_of_mem _ mz,w⟩
  obtain ⟨M,nm,len,cover⟩ := build
  exact len ▸ bound M nm (fun y m => (cover y m).1)

omit [Fintype Id] [DecidableEq Id] in
/-- Parent pulseCount. Disjoint budget not required between different devices. -/
private theorem byHolder {α : Type} (R : Id → α → Prop)
    (bound : ∀ v, AtMost k (R v)) (L : List Id) :
    AtMost (L.length*k) (fun s => ∃ v ∈ L, R v s) := by
  induction L with
  | nil =>
    intro M _ h
    cases M with
    | nil => simp
    | cons a M => simpa using h a (by simp)
  | cons v L ih =>
    intro M nd h
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    by_contra! long
    obtain ⟨s,m,n,g⟩ := (bound v).exists_neither ih nd long
    obtain ⟨w,mw,e⟩ := h s m
    rcases List.mem_cons.mp mw with eq|l
    · exact n (eq ▸ e)
    exact g ⟨w,l,e⟩

/-- Parent parallelHolders. Count only holders in the relevant backward cone,
including those who have since departed. Windows may touch at an endpoint. -/
theorem pulseCount (few : (env.run b).FewChanges k T) (hi : p+Δ+Δ ≤ r)
    (u : Id) (S : Nat → Prop) (sep : ∀ s t, S s → S t → s < t → s+Δ+Δ ≤ t)
    (L : List Id) (cover : ∀ v, Layer env b u (p+Δ+Δ) v →
      (∃ t ≤ r, r-T ≤ t ∧ Past (env.run b) T r u t v) → v ∈ L) :
    AtMost (L.length*(k+1)) (fun s => S s ∧ r-T+Δ ≤ s ∧ s ≤ p ∧ Pulse env b T r s u) := by
  let E := env.run b
  let Learn := fun v s => S s ∧ ¬ Layer env b u s v ∧ u ∈ E.memory (s+Δ+Δ+1) v
  let Loss := fun v s => S s ∧ r-T+Δ ≤ s ∧ s ≤ p ∧ ∃ t, s+Δ ≤ t ∧ t < s+Δ+Δ ∧ ∃ c, E.Near t v c
  have each (v : Id) : AtMost (k+1) (fun s => Loss v s ∨ Learn v s) := by
    have once : AtMost 1 (Learn v) := by
      have diff {s t} (a : Learn v s) (b' : Learn v t) (l : s < t) : False :=
        b'.2.1 (.inr (retainID env a.2.2 (sep s t a.1 b'.1 l)))
      intro M nd all
      match M with
      | [] | [_] => simp
      | s::t::M =>
        have a := all s (by simp)
        have g := all t (by simp)
        rcases lt_trichotomy s t with l|eq|l
        · exact (diff a g l).elim
        · subst t; simp at nd
        exact (diff g a l).elim
    have lost : AtMost k (Loss v) := by
      apply byCharge (few (r-T) v) (fun s z => S s ∧ s+Δ ≤ z.1 ∧ z.1 < s+Δ+Δ)
      · rintro s ⟨a,l,h,t,f,g,c,w⟩
        refine ⟨(t,c),⟨?_,?_,w⟩,a,f,g⟩ <;> dsimp <;> omega
      rintro s t z ⟨a,l,h⟩ ⟨g,f,w⟩
      rcases lt_trichotomy s t with m|eq|m
      · have := sep s t a g m; omega
      · exact eq
      have := sep t s g a m; omega
    intro M nd all
    by_contra! long
    obtain ⟨s,m,n,g⟩ := lost.exists_neither once nd long
    exact (all s m).elim n g
  apply AtMost.mono (byHolder _ each L)
  rintro s ⟨a,l,h,learn|loss⟩
  · obtain ⟨t,g,f,v,w,n,m⟩ := learn
    exact ⟨v,cover v (.inr (retainID env m (by omega))) ⟨t,g,by omega,w⟩,.inr ⟨a,n,m⟩⟩
  obtain ⟨t,g,f,v,w,c,cost⟩ := loss
  exact ⟨v,cover v (c.imp_right (fun m => retainID env m (by omega))) ⟨t,by omega,by omega,w⟩,
    .inl ⟨a,l,h,t,g,f,cost⟩⟩

/-- Apply directly to the last conjunct of parallelPulse. All but the same
pair budget require large holder sets at both endpoints. -/
theorem parallelHolders {A B : List Id} {m : Nat}
    (few : (env.run b).FewChanges k T) (hi : p+Δ+Δ ≤ r)
    (lim : AtMost m (fun z : Id × Id => z.1 ∈ A ∧ z.2 ∈ B ∧ ∃ s, r-T+Δ ≤ s ∧ s ≤ p ∧
      (¬ Pulse env b T r s z.1 ∨ ¬ Pulse env b T r s z.2)))
    (S : List Nat) (nd : S.Nodup) (range' : ∀ s ∈ S, r-T+Δ ≤ s ∧ s ≤ p)
    (sep : ∀ s t, s ∈ S → t ∈ S → s < t → s+Δ+Δ ≤ t) :
    AtMost m (fun z : Id × Id => z.1 ∈ A ∧ z.2 ∈ B ∧ ∃ u, (u = z.1 ∨ u = z.2) ∧
      ∃ L : List Id, L.length*(k+1) < S.length ∧ ∀ v, Layer env b u (p+Δ+Δ) v →
        (∃ t ≤ r, r-T ≤ t ∧ Past (env.run b) T r u t v) → v ∈ L) := by
  apply AtMost.mono lim
  rintro z ⟨a,b',u,e,L,long,cover⟩
  obtain ⟨s,h,n⟩ := (pulseCount few hi u (· ∈ S) sep L cover).exists_not nd long
  obtain ⟨l,g⟩ := range' s h
  have miss : ¬ Pulse env b T r s u := fun w => n ⟨h,l,g,w⟩
  refine ⟨a,b',s,l,g,?_⟩
  rcases e with eq|eq
  · subst u; exact .inl miss
  subst u; exact .inr miss

end Mesh.Replay
