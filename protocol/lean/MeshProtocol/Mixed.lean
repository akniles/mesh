import MeshProtocol.ReplayLink

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (env : Environment (proto Id q) Δ)

/-- Confinement through d. Training may cross the boundary if its
pairs cannot support a mature return after the reset. -/
theorem confined {T s d : Nat} {b : Randomness Id} (C : Id → Prop) (R : Id → Id → Prop)
    (off : ∀ x, C x → ¬ (env.run b).online s x)
    (closed : ∀ r, s < r → r+T ≤ d → ∀ x y, (env.run b).contact r x y → (C x ↔ C y))
    (internal : ∀ r, s < r → r+T ≤ d → ∀ x y, R x y →
      (∀ i, r ≤ i → i ≤ r+T → (env.run b).allowed i x y) → (C x ↔ C y))
    {t : Nat} {x y : Id} (bond : (env.run (select R)).Bonded T t x y)
    (lo : s < t) (hi : t ≤ d) : C x ↔ C y := by
  let E := env.run (select R)
  have out {z} (on : E.online s z) : ¬ C z := fun h =>
    off z h ((env.online_is_fixed _ b _ _).mp on)
  have cross {u v r} (a : ∀ i, r ≤ i → i ≤ r+T → E.allowed i u v)
      (l : s < r+T) (h : r ≤ s) : C u ↔ C v := by
    have e := a s h l.le
    exact iff_of_false (out (E.allowed_online e).1) (out (E.allowed_online (E.allowed_symm e)).1)
  induction bond with
  | self => rfl
  | @contact r u v c a =>
    by_cases h : s < r
    · exact closed r h hi u v ((env.contact_is_fixed _ b _ _ _).mp c)
    exact cross a lo (by omega)
  | @back _ _ _ r l _ _ _ a =>
    by_cases h : s < r
    · rcases onlySelected env R l with p | p
      · exact internal _ h hi _ _ p (fun i j k => (env.allowed_is_fixed _ b _ _ _).mp (a i j k))
      exact (internal _ h hi _ _ p (fun i j k =>
        (env.allowed_is_fixed _ b _ _ _).mp (E.allowed_symm (a i j k)))).symm
    exact cross a lo (by omega)
  | @keep r u v old _ _ ih =>
    by_cases h : s < r
    · exact ih h (by omega)
    have eq : r = s := by omega
    subst r
    exact iff_of_false (out old.onlineLeft) (out old.symm.onlineLeft)
  | symm _ ih => exact (ih lo hi).symm
  | trans _ _ i j => exact (i lo hi).trans (j lo hi)

/-- Once a small replay witness exists, growth propagates both the
bond on that tape and physical availability on every other tape. -/
theorem extendWitness {k T n₀ a f pct s d : Nat} {W : Nat → Nat}
    (adm : env.Admissible k T n₀ a f pct W) {b : Randomness Id}
    {x y : Id} (C : Id → Prop) (cy : C y) (small : ∃ n < n₀, AtMost n C)
    (off : ∀ z, C z → ¬ (env.run b).online s z)
    (closed : ∀ r, s < r → r+T ≤ d → ∀ u v, (env.run b).contact r u v → (C u ↔ C v))
    (R : Id → Id → Prop)
    (internal : ∀ r, s < r → r+T ≤ d → ∀ u v, R u v →
      (∀ i, r ≤ i → i ≤ r+T → (env.run b).allowed i u v) → (C u ↔ C v))
    (bond : (env.run (select R)).Bonded T (s+1+T) x y)
    (av : ∀ i, s+1 ≤ i → i ≤ s+1+T → (env.run b).allowed i x y) :
    ∀ i, s+1 ≤ i → i ≤ d+1 → (env.run b).allowed i x y := by
  let E := env.run (select R)
  have ne := ((env.run b).allowed_online (av _ le_rfl (by omega))).2
  have step {t} (l : s+1+T ≤ t) (h : t ≤ d) (p : E.Bonded T t x y) :
      ∀ ω, (env.run ω).allowed (t+1) x y := by
    obtain ⟨n,lt,m⟩ := small
    exact env.protectedAcrossBits adm ne ⟨select R,p,n,lt,fun L nd all => m L nd
      (fun z hz => (confined env C R off closed internal (all z hz) (by omega) h).mp cy)⟩
  have carry : ∀ t, s+1+T ≤ t → t ≤ d → E.Bonded T t x y := by
    intro t l
    induction l with
    | refl => exact fun _ => bond
    | @step t l ih =>
      intro h
      have p := ih (by omega)
      have e := step l (by omega) p (select R)
      exact .keep p (E.allowed_online e).1 (E.allowed_online (E.allowed_symm e)).1
  intro i l h
  by_cases early : i ≤ s+1+T
  · exact av i l early
  cases i with
  | zero => omega
  | succ i => exact step (by omega) (by omega) (carry i (by omega) (by omega)) b

/-- Each edge can use its own small witness, even if the actual joined
class is large. d is the last tick before a crossing contact matures. -/
theorem keepMixed {k T n₀ a f pct s d : Nat} {W : Nat → Nat}
    (adm : env.Admissible k T n₀ a f pct W) {b : Randomness Id}
    {x y : Id} (C : Id → Prop) (cx : C x) (cy : C y)
    (small : ∃ n < n₀, AtMost n C)
    (off : ∀ z, C z → ¬ (env.run b).online s z)
    (closed : ∀ r, s < r → r+T ≤ d → ∀ u v, (env.run b).contact r u v → (C u ↔ C v))
    (origin : (env.run b).contact (s+1) x y ∨
      ∃ p r, (env.run b).contact p x y ∧ p+Δ ≤ r ∧
        (∀ t, p ≤ t → t ≤ r → (env.run b).allowed t x y) ∧ r < s ∧
        (∀ t, r < t → t ≤ s → ¬ (env.run b).online t y) ∧
        (∀ t, s+1 ≤ t → t ≤ s+1+T → (env.run b).allowed t x y))
    (bit : gate q ((env.run b).bits (s+1) x) y = true) (delay : Δ ≤ T) :
    ∀ t, s+1+T ≤ t → t ≤ d+1 → (env.run b).linked t x y := by
  have seed : y ∈ (env.run b).memory (s+1+1) x ∧
      ∀ i, s+1 ≤ i → i ≤ d+1 → (env.run b).allowed i x y := by
    rcases origin with c | ⟨p,r,c,time,av,gap,sleep,back⟩
    · have stable := (adm b).2.2.2.2.2.2.1 _ _ _ c
      have on := ((env.run b).allowed_online (stable _ le_rfl (by omega))).1
      refine ⟨remembered env c on le_rfl,extendWitness env adm C cy small off closed
        (fun _ _ => False) (by simp) ?_ stable⟩
      exact .contact ((env.contact_is_fixed b _ _ _ _).mp c)
        (fun i l h => (env.allowed_is_fixed b _ _ _ _).mp (stable i l h))
    let R := fun u v => u = x ∧ v = y
    have on := ((env.run b).allowed_online (av p le_rfl (by omega))).1
    have out : ∀ t, r < t → t ≤ s → ¬ (env.run (select R)).online t y :=
      fun t l h awake => sleep t l h ((env.online_is_fixed _ b _ _).mp awake)
    refine ⟨remembered env c on (by omega),extendWitness env adm C cy small off closed R ?_ ?_ back⟩
    · rintro _ _ _ u v ⟨rfl,rfl⟩ _
      exact iff_of_true cx cy
    exact .back (trained env R ⟨rfl,rfl⟩ c time av) (by omega)
      (fun t l h => out t l (by omega)) (out _ (by omega) (by omega))
      (fun t l h => (env.allowed_is_fixed b _ _ _ _).mp (back t l h))
  intro t l h
  exact enabled env seed.1 bit (by omega) (fun i j k => seed.2 i j (k.trans h))

end Mesh.Replay
