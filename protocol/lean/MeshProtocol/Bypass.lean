import MeshProtocol.Residual

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (env : Environment (proto Id q) Δ)
  {k T n₀ a f pct s : Nat} {W : Nat → Nat} {b : Randomness Id} {x y : Id}

/-- Parent: bypassDepartures. The two complements of the surviving sides
cover the class, even with arbitrarily many departures. Charge only survivors. -/
theorem survivorCut (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T)
    (delay : Δ ≤ T) (pctOk : pct ≤ 100) (threshold : 200*k < pct*n₀)
    (bits : ∀ i j : Id, gate q ((env.run b).bits s i) j = true)
    (last : ∀ i j : Id, gate q ((env.run b).bits (s+T-Δ) i) j = true)
    (w : Randomness Id) (z : Id)
    (large : ¬ ∃ n < n₀, AtMost n ((env.run w).network T (s+T) z))
    (routes : ∀ i j, (env.run w).network T (s+T) z i → (env.run w).network T (s+T) z j →
      ∃ n, n*Δ+Δ ≤ T ∧ Within (WakeEdge env b s T) n i j)
    (mx : (env.run w).network T (s+T) z x) (my : (env.run w).network T (s+T) z y)
    (ox : (env.run b).online (s+T+1) x) (oy : (env.run b).online (s+T+1) y)
    (C : Id → Prop) (closed : ∀ i j, (env.run b).linked (s+T+1) i j → (C i ↔ C j)) :
    C x ↔ C y := by
  classical
  let E := env.run b
  let N := (env.run w).network T (s+T) z
  let L := (Finset.univ : Finset Id).toList
  let B := fun P : Id → Prop => L.filter fun i => decide (N i ∧ ¬ (E.online (s+T+1) i ∧ P i))
  have mb (P i) : i ∈ B P ↔ N i ∧ ¬ (E.online (s+T+1) i ∧ P i) := by
    simp only [B,L,List.mem_filter,Finset.mem_toList,Finset.mem_univ,true_and,decide_eq_true_eq]
  have thin (P : Id → Prop) (cl : ∀ i j, E.linked (s+T+1) i j → (P i ↔ P j))
      (u : Id) (m : N u) (o : E.online (s+T+1) u) (p : P u) : pct*(B P).length ≤ 100*k := by
    let A := L.filter fun i => decide (N i ∧ E.online (s+T+1) i ∧ P i)
    have ma (i) : i ∈ A ↔ N i ∧ E.online (s+T+1) i ∧ P i := by simp [A,L]
    have co : ∀ i, N i ↔ i ∈ A ∨ i ∈ B P := by
      intro i
      rw [ma,mb,← and_or_left]
      exact ⟨fun h => ⟨h,Classical.em _⟩,And.left⟩
    by_contra! wide
    obtain ⟨i,hi,j,hj,l⟩ := mixedReplayRepair env adm pos delay pctOk w z A (B P)
      (List.Nodup.filter _ (Finset.nodup_toList _)) (List.Nodup.filter _ (Finset.nodup_toList _))
      (fun i h g => ((mb P i).mp g).2 ((ma i).mp h).2) co
      (List.length_pos_of_mem ((ma u).mpr ⟨m,o,p⟩)) wide (fun i h => ((ma i).mp h).2.1) bits last
      (fun i h j g _ => routes j i ((mb P j).mp g).1 ((ma i).mp h).1)
    exact ((mb P j).mp hj).2 ⟨(E.allowed_online (E.allowed_symm ((E.link_next _ _ _).mp l).1)).1,
      (cl i j l).mp ((ma i).mp hi).2.2⟩
  let D := fun i => ¬ C i
  have big : n₀ ≤ (B C).length + (B D).length := by
    by_contra! h
    apply large
    refine ⟨_,h,?_⟩
    intro l nd all
    rw [← List.length_append]
    apply nd.length_le_of_subset
    intro i hi
    rw [List.mem_append,mb,mb]
    have ni : N i := all i hi
    by_cases c : C i
    · exact .inr ⟨ni,fun h => h.2 c⟩
    exact .inl ⟨ni,fun h => c h.2⟩
  have le := Nat.mul_le_mul_left pct big
  rw [Nat.mul_add] at le
  have tc := thin C closed
  have td := thin D (fun i j l => not_congr (closed i j l))
  constructor
  · intro h; by_contra g
    have := tc x mx ox h
    have := td y my oy g
    omega
  intro h; by_contra g
  have := tc y my oy h
  have := td x mx ox g
  omega

/-- Replay both directions plus all reset-neutral prerequisites. -/
def Spoke (b : Randomness Id) (S T : Nat) (d x : Id) : Prop :=
  (env.run b).Bonded T (S+T) d x ∧ WakeEdge env b S T d x ∧
  ∀ R : Id → Id → Prop, R d x → R x d → (env.run (select (pad env b S T R))).Bonded T (S+T) d x

theorem flipEdge (h : WakeEdge env b s T x y) : WakeEdge env b s T y x := by
  refine ⟨?_,fun t l r => (env.run b).allowed_symm (h.2 t l r)⟩
  rcases h.1 with c | c | ⟨r,l,e⟩
  · exact .inr (.inl c)
  · exact .inl c
  exact .inr (.inr ⟨r,l,reverseLink (env.run b) e⟩)

theorem flipSpoke (h : Spoke env b s T x y) : Spoke env b s T y x :=
  ⟨h.1.symm,flipEdge env h.2.1,fun R p q => (h.2.2 R q p).symm⟩

theorem directSpoke {r p : Nat} (l : (env.run b).linked r x y) (gap : r < s)
    (sleep : ∀ i, r < i → i < s → ¬ (env.run b).online i y) (out : ¬ (env.run b).online (r+1) y)
    (av : ∀ t, s ≤ t → t ≤ s+T → (env.run b).allowed t x y)
    (c : (env.run b).contact p x y) (time : p+Δ ≤ r)
    (old : ∀ t, p ≤ t → t ≤ r → (env.run b).allowed t x y) : Spoke env b s T x y := by
  refine ⟨.back l gap sleep out av,⟨.inr (.inr ⟨r,gap,l⟩),av⟩,?_⟩
  intro R pick _
  exact .back (trained env (pad env b s T R) (.inl pick) c time old) gap
    (fun t a h on => sleep t a h ((env.online_is_fixed _ b _ _).mp on))
    (fun on => out ((env.online_is_fixed _ b _ _).mp on))
    (fun t a h => (env.allowed_is_fixed b _ _ _ _).mp (av t a h))

/-- Parent: wakeFold with a survivor label. A departed center has no wake
contact; its two surviving neighbors agree on every actual link cut. -/
theorem bypassDepartures {d : Id} (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T)
    (delay : Δ ≤ T) (time : 2*n₀*Δ ≤ T) (pctOk : pct ≤ 100) (threshold : 200*k < pct*n₀)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) d z → ¬ (env.run b).online s z)
    (bits : ∀ i j : Id, gate q ((env.run b).bits (s+1) i) j = true)
    (last : ∀ i j : Id, gate q ((env.run b).bits (s+1+T-Δ) i) j = true)
    (gone : ¬ (env.run b).online (s+1+T+1) d)
    (hx : Spoke env b (s+1) T d x) (hy : Spoke env b (s+1) T d y)
    (ox : (env.run b).online (s+1+T+1) x) (oy : (env.run b).online (s+1+T+1) y)
    (C : Id → Prop) (closed : ∀ i j, (env.run b).linked (s+1+T+1) i j → (C i ↔ C j)) :
    C x ↔ C y := by
  let E := env.run b
  let N := E.Bonded T (s+1+T) d
  let G := E.FreshGroup T (s+1)
  let U := fun i => N i ∧ (i = d ∨ G x i ∨ G y i)
  let R := fun i j => (i = d ∧ (j = x ∨ j = y)) ∨ (j = d ∧ (i = x ∨ i = y))
  have mx := hx.2.2 R (.inl ⟨rfl,.inl rfl⟩) (.inr ⟨rfl,.inl rfl⟩)
  have my := hy.2.2 R (.inl ⟨rfl,.inr rfl⟩) (.inr ⟨rfl,.inr rfl⟩)
  let F := pad env b (s+1) T R
  refine survivorCut env adm pos delay pctOk threshold bits last (select F) d ?_ ?_ mx my ox oy C closed
  · intro small
    have ne : x ≠ d := fun e => gone (e ▸ ox)
    have a := (adm (select F)).2.2.2.2.1 _ _ _ mx.symm ne small
    exact gone (E.allowed_online (E.allowed_symm ((env.allowed_is_fixed _ b _ _ _).mp a))).1
  have ud : U d := ⟨.self hx.1.onlineLeft,.inl rfl⟩
  have ux : U x := ⟨hx.1,.inr (.inl .here)⟩
  have uy : U y := ⟨hy.1,.inr (.inr .here)⟩
  have size : AtMost (2*n₀) U := by
    obtain ⟨i,li,si⟩ := (adm b).2.2.2.2.2.1 (s+1) x
    obtain ⟨j,lj,sj⟩ := (adm b).2.2.2.2.2.1 (s+1) y
    have both : AtMost (i+j) (fun z => G x z ∨ G y z) := by
      intro L nd all
      by_contra! h
      obtain ⟨z,m,a,c⟩ := si.exists_neither sj nd h
      exact (all z m).elim a c
    intro L nd all
    by_contra! h
    obtain ⟨z,m,a,c⟩ := (AtMost.of_list [d]).exists_neither both nd (by simp; omega)
    exact (all z m).2.elim (fun e => a (by simp [e])) c
  have stable := (adm b).2.2.2.2.2.2.1
  have fresh {i} (m : N i) : ¬ E.Settled T (s+1) i := fun a => off i m (a s (by omega) (by omega))
  have move {i j} (h : U i) (c : E.contact (s+1) i j ∨ E.contact (s+1) j i) : U j := by
    have nj : N j := h.1.trans (c.elim (StableContacts.bond E stable)
      (fun p => (StableContacts.bond E stable p).symm))
    have fc : E.FreshContact T (s+1) i j := ⟨_,le_rfl,by omega,c,fresh h.1,fresh nj⟩
    rcases h.2 with eq | g
    · have l : E.linked (s+1+T+1) i j := c.elim (fun a => wakeContact env adm pos off h.1 a (bits i j) delay)
        (fun a => reverseLink E (wakeContact env adm pos off nj a (bits j i) delay))
      exact (gone (eq ▸ (E.allowed_online ((E.link_next _ _ _).mp l).1).1)).elim
    exact ⟨nj,.inr (g.imp (fun a => a.next fc) (fun a => a.next fc))⟩
  have inside : ∀ i j, R i j → U i ∧ U j ∧ WakeEdge env b (s+1) T i j := by
    rintro i j (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩)
    · exact ⟨ud,ux,hx.2.1⟩
    · exact ⟨ud,uy,hy.2.1⟩
    · exact ⟨ux,ud,flipEdge env hx.2.1⟩
    exact ⟨uy,ud,flipEdge env hy.2.1⟩
  intro i j mi mj
  obtain ⟨n,lt,r⟩ := regionRoutes env adm F U _ size (fun z h => off z h.1)
    (fun _ _ c => ⟨fun h => move h (.inl c),fun h => move h (.inr c)⟩)
    (fun i j h a => inside i j (h.resolve_right a)) ud mi mj
  exact ⟨n,by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right Δ lt).trans time,r⟩
end Mesh.Replay
