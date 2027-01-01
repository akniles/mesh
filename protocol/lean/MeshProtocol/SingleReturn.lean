import MeshProtocol.LargeRepair

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (env : Environment (proto Id q) Δ)
  {k T n₀ a f pct s : Nat} {W : Nat → Nat} {b : Randomness Id} {x y : Id}

/-- Common route certificate for singleReturnRepair and bypassDepartures. -/
theorem regionRoutes (adm : env.Admissible k T n₀ a f pct W)
    (R : Id → Id → Prop) (C : Id → Prop) (cap : Nat) (size : AtMost cap C)
    (off : ∀ i, C i → ¬ (env.run b).online s i)
    (move : ∀ i j, (env.run b).contact (s+1) i j → (C i ↔ C j))
    (inside : ∀ i j, R i j → ¬ neutral env b (s+1) T i j → C i ∧ C j ∧ WakeEdge env b (s+1) T i j)
    {z u v : Id} (cz : C z)
    (hu : (env.run (select R)).network T (s+1+T) z u)
    (hv : (env.run (select R)).network T (s+1+T) z v) :
    ∃ n < cap, Within (WakeEdge env b (s+1) T) n u v := by
  let E := env.run b
  have stable := (adm b).2.2.2.2.2.2.1
  have cu : C u := (neutralCut env (ω := b) C R off move
    (fun i j r a => iff_of_true (inside i j r a).1 (inside i j r a).2.1) hu (by omega) le_rfl).mp cz
  let P := WakeEdge env b (s+1) T
  let D := fun z => ∃ L : List Id, L.Nodup ∧ z ∈ L ∧ ∀ i ∈ L, C i ∧ ∃ n < L.length, Within P n u i
  have du : D u := ⟨[u],by simp,by simp,by simp only [List.mem_singleton]; rintro i rfl; exact ⟨cu,0,by simp,.here ..⟩⟩
  have step {i j} (h : D i) (next : C i → C j) (p : P i j) : D j := by
    obtain ⟨L,nd,hi,all⟩ := h
    by_cases hj : j ∈ L
    · exact ⟨L,nd,hj,all⟩
    refine ⟨j::L,List.nodup_cons.mpr ⟨hj,nd⟩,by simp,?_⟩
    intro z hz
    simp only [List.length_cons]
    rcases List.mem_cons.mp hz with rfl | m
    · obtain ⟨ci,n,lt,r⟩ := all i hi
      exact ⟨next ci,n+1,by omega,r.next p⟩
    obtain ⟨cz,n,lt,r⟩ := all z m
    exact ⟨cz,n,by omega,r⟩
  have rev {i j} (p : P i j) : P j i := by
    refine ⟨?_,fun t l h => E.allowed_symm (p.2 t l h)⟩
    rcases p.1 with c | c | ⟨r,l,e⟩
    · exact .inr (.inl c)
    · exact .inl c
    exact .inr (.inr ⟨r,l,reverseLink E e⟩)
  have dv : D v := by
    apply (neutralCut env (ω := b) D R _ _ _ (hu.symm.trans hv) (by omega) le_rfl).mp du
    · rintro z ⟨L,_,m,h⟩; exact off z (h z m).1
    · intro i j c
      have p : P i j := ⟨.inl c,stable _ _ _ c⟩
      exact ⟨fun h => step h (move i j c).mp p,fun h => step h (move i j c).mpr (rev p)⟩
    · intro i j r a
      obtain ⟨ci,cj,e⟩ := inside i j r a
      exact ⟨fun h => step h (fun _ => cj) e,fun h => step h (fun _ => ci) (rev e)⟩
  obtain ⟨L,nd,m,all⟩ := dv
  obtain ⟨_,n,lt,r⟩ := all v m
  exact ⟨n,lt.trans_le (size L nd (fun i h => (all i h).1)),r⟩

/-- Parent: singleReturnRepair. The replay need not reproduce the old link
for this upper bound. Two reset cuts: first bound the region, then close
actual routes inside it, growing a duplicate-free certificate on demand. -/
theorem pairRoutes (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) x z → ¬ (env.run b).online s z)
    (bond : (env.run b).Bonded T (s+1+T) x y)
    (edge : WakeEdge env b (s+1) T x y)
    {u v : Id} {R : Id → Id → Prop}
    (only : ∀ i j, R i j → ¬ neutral env b (s+1) T i j → i = x ∧ j = y)
    (hu : (env.run (select R)).network T (s+1+T) y u)
    (hv : (env.run (select R)).network T (s+1+T) y v) :
    ∃ n < 2*n₀, Within (WakeEdge env b (s+1) T) n u v := by
  let E := env.run b

  let N := E.Bonded T (s+1+T) x
  let G := E.FreshGroup T (s+1)
  let C := fun z => N z ∧ (G x z ∨ G y z)
  have cx : C x := ⟨.self bond.onlineLeft,.inl .here⟩
  have cy : C y := ⟨bond,.inr .here⟩
  have stable := (adm b).2.2.2.2.2.2.1
  have fresh {z} (h : N z) : ¬ E.Settled T (s+1) z := fun a => off z h (a s (by omega) (by omega))
  have move {i j} (h : C i) (c : E.contact (s+1) i j ∨ E.contact (s+1) j i) : C j := by
    have nj : N j := h.1.trans (c.elim (StableContacts.bond E stable)
      (fun p => (StableContacts.bond E stable p).symm))
    have f' : E.FreshContact T (s+1) i j := ⟨_,le_rfl,by omega,c,fresh h.1,fresh nj⟩
    exact ⟨nj,h.2.imp (fun g => g.next f') (fun g => g.next f')⟩
  refine regionRoutes env adm R C (2*n₀) ?_ (fun z h => off z h.1)
    (fun _ _ c => ⟨fun h => move h (.inl c),fun h => move h (.inr c)⟩)
    (by intro i j h a; obtain ⟨rfl,rfl⟩ := only i j h a; exact ⟨cx,cy,edge⟩) cy hu hv
  intro L nd all
  obtain ⟨i,li,si⟩ := (adm b).2.2.2.2.2.1 (s+1) x
  obtain ⟨j,lj,sj⟩ := (adm b).2.2.2.2.2.1 (s+1) y
  by_contra! big
  obtain ⟨z,hz,nx,ny⟩ := si.exists_neither sj nd (by omega)
  exact (all z hz).2.elim nx ny

theorem singleRoutes (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) x z → ¬ (env.run b).online s z)
    (bond : (env.run b).Bonded T (s+1+T) x y)
    (edge : WakeEdge env b (s+1) T x y) {u v : Id}
    (hu : (env.run (select fun i j => i = x ∧ j = y)).network T (s+1+T) y u)
    (hv : (env.run (select fun i j => i = x ∧ j = y)).network T (s+1+T) y v) :
    ∃ n < 2*n₀, Within (WakeEdge env b (s+1) T) n u v :=
  pairRoutes env adm pos off bond edge (fun _ _ h _ => h) hu hv
end Mesh.Replay
