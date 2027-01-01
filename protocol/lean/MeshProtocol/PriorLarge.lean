import MeshProtocol.Frontier

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (env : Environment (proto Id q) Δ) (b : Randomness Id)

/-- Before the second round of maturities all introductions that could
contribute fit one fresh window. Use a two-way closure to handle symmetry. -/
theorem initialFresh {T t : Nat} {x y : Id}
    (h : (env.run (select (fun _ _ => False))).Bonded T t x y) (early : t ≤ 2*T) :
    (env.run b).FreshGroup T T x y := by
  let E := env.run b
  suffices ∀ z, E.FreshGroup T T z x ↔ E.FreshGroup T T z y from (this x).mp .here
  induction h with
  | self _ => exact fun _ => Iff.rfl
  | back l _ _ _ _ => exact ((onlySelected env _ l).elim id id).elim
  | @contact i u v c a =>
    have contact := (env.contact_is_fixed _ b i u v).mp c
    have pos : 0 < i := Nat.pos_of_ne_zero fun eq => E.nobody u
      ((env.online_is_fixed _ b i u).mp (by
        have on := ((env.run _).allowed_online (a i le_rfl (by omega))).1
        exact on) |> fun h => eq ▸ h)
    have fresh (w : Id) : ¬ E.Settled T i w := fun st => E.nobody w (st 0 (by omega) (by omega))
    exact fun _ => ⟨fun g => .next g ⟨i,by omega,by omega,.inl contact,fresh _,fresh _⟩,
      fun g => .next g ⟨i,by omega,by omega,.inr contact,fresh _,fresh _⟩⟩
  | keep _ _ _ ih => exact ih (by omega)
  | symm _ ih => exact fun z => (ih early z).symm
  | trans _ _ i j => exact fun z => (i early z).trans (j early z)

/-- The witness class is common to every tape, not just large separately. -/
def CommonLarge (T n₀ s : Nat) (x : Id) : Prop :=
  ∃ t, 2*T < t ∧ t < s ∧ ¬ ∃ n < n₀, AtMost n (fun y => ∀ ω, (env.run ω).Bonded T t x y)

theorem fixedBond {T t : Nat} {x y : Id}
    (h : (env.run (select (fun _ _ => False))).Bonded T t x y) :
    (env.run b).Bonded T t x y := by
  induction h with
  | self on => exact .self ((env.online_is_fixed _ b _ _).mp on)
  | back l _ _ _ _ => exact ((onlySelected env _ l).elim id id).elim
  | contact c a =>
    exact .contact ((env.contact_is_fixed _ b _ _ _).mp c)
      (fun r lo hi => (env.allowed_is_fixed _ b _ _ _).mp (a r lo hi))
  | keep _ u v ih => exact ih.keep ((env.online_is_fixed _ b _ _).mp u) ((env.online_is_fixed _ b _ _).mp v)
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

theorem priorLarge {k T n₀ a f pct s : Nat} {W : Nat → Nat} {x : Id}
    (adm : env.Admissible k T n₀ a f pct W) (p : PriorBond env b T s x)
    (off : ¬ (env.run b).online s x) : CommonLarge env T n₀ s x := by
  let w : Randomness Id := select (fun _ _ => False)
  let E := env.run w
  obtain ⟨i,y,_,lt,c,_⟩ := p
  have st := (adm w).2.2.2.2.2.2.1
  have pair : E.Bonded T (i+T) y x ∧ y ≠ x := by
    rcases c with h | h
    · have d := (env.contact_is_fixed b w _ _ _).mp h
      exact ⟨(st.bond E d).symm,Ne.symm (E.allowed_online (st i x y d i le_rfl (by omega))).2⟩
    have d := (env.contact_is_fixed b w _ _ _).mp h
    exact ⟨st.bond E d,(E.allowed_online (st i y x d i le_rfl (by omega))).2⟩
  by_contra no
  have carry (r : Nat) (lo : i+T ≤ r) (hi : r ≤ s) : E.Bonded T r y x := by
    induction r, lo using Nat.le_induction with
    | base => exact pair.1
    | succ r _ ih =>
      apply ((adm w).2.2.2.2.1.next (ih (by omega)) pair.2 _).2.2
      by_cases early : r ≤ 2*T
      · obtain ⟨n,h,bound⟩ := (adm b).2.2.2.2.2.1 T x
        exact ⟨n,h,fun l nd all => bound l nd fun z hz => initialFresh env b (all z hz) early⟩
      by_contra large
      apply no
      refine ⟨r,by omega,by omega,?_⟩
      rintro ⟨n,h,bound⟩
      exact large ⟨n,h,fun l nd all => bound l nd fun z hz ω => fixedBond env ω (all z hz)⟩
  exact off ((env.online_is_fixed w b _ _).mp (carry s lt.le le_rfl).symm.onlineLeft)

theorem priorLargeLoss {k T n₀ a f pct s : Nat} {W : Nat → Nat} {u v : Id}
    (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T)
    (delay : Δ ≤ T) (start : 2 < n₀) (time : 2*n₀*Δ ≤ T) (pctOk : pct ≤ 100)
    (threshold : 200*k < pct*n₀) (bond : (env.run b).Bonded T (s+1+T) u v)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) u z → ¬ (env.run b).online s z)
    (bits : ∀ i j : Id, gate q ((env.run b).bits (s+1) i) j = true)
    (last : ∀ i j : Id, gate q ((env.run b).bits (s+1+T-Δ) i) j = true)
    (ou : (env.run b).online (s+1+T+1) u) (ov : (env.run b).online (s+1+T+1) v)
    (fail : ¬ Path ((env.run b).linked (s+1+T+1)) u v) :
    ∃ r x y, r < s ∧ (env.run b).linked r x y ∧ CommonLarge env T n₀ s x ∧
      CommonLarge env T n₀ s y ∧ ExceptionAt env b (neutral env b (s+1) T) r := by
  obtain ⟨r,x,y,lt,l,p,h,a₁,a₂,e⟩ := frontierLoss env b adm pos delay start time pctOk
    threshold bond off bits last ou ov fail
  exact ⟨r,x,y,lt,l,priorLarge env b adm p a₁,priorLarge env b adm h a₂,e⟩
end Mesh.Replay
