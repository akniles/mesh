import MeshProtocol.Locality
import MeshProtocol.Flood

namespace Mesh.Replay
open Execution Flood
noncomputable section
variable {Id : Type} [Fintype Id] [DecidableEq Id]

/-- q+1 bits per possible destination. The replay outcome only needs one
bit per block; on ordinary outcomes a block rarely consists of zeros. -/
def gate (q : Nat) (bits : Nat → Bool) (x : Id) : Bool :=
  (List.range (q+1)).any fun j => bits (Nat.pair (Fintype.equivFin Id x).val j)

def proto (Id : Type) [Fintype Id] [DecidableEq Id] (q : Nat) : Protocol Id Id (List Id) :=
  { Flood.proto Id with step := fun m es bits =>
      let l := (m ++ es.flatMap learn).dedup
      (l, (emit l).filter fun a => match a with
        | .link x => gate q bits x
        | _ => true) }

variable {q Δ : Nat} (env : Environment (proto Id q) Δ)

def select (R : Id → Id → Prop) : Randomness Id := by
  classical
  exact fun (t,x,i) => decide (∃ y, R x y ∧ (Fintype.equivFin Id y).val = (Nat.unpair i).1)

theorem selected (R : Id → Id → Prop) (s : Nat) (x y : Id) :
    gate q ((env.run (select R)).bits s x) y = true ↔ R x y := by
  classical
  simp only [gate,List.any_eq_true,env.bits_are_used,select,Nat.unpair_pair,decide_eq_true_eq]
  constructor
  · rintro ⟨_,_,z,h,e⟩
    exact (show z = y from (Fintype.equivFin Id).injective (Fin.ext e)) ▸ h
  exact fun h => ⟨0,List.mem_range.mpr (by omega),y,h,rfl⟩

theorem dial (R : Id → Id → Prop) (s : Nat) (x y : Id) :
    .link y ∈ (env.run (select R)).actions s x ↔
    (env.run (select R)).online s x ∧ y ∈ (env.run (select R)).memory (s+1) x ∧ R x y := by
  by_cases on : (env.run (select R)).online s x
  · have h := (env.run (select R)).runs on
    have a := congrArg Prod.snd h
    have b := congrArg Prod.fst h
    dsimp only [proto] at a b
    simp [a,b,on,emit,selected env]
  simp [((env.run (select R)).sleeps on).2,on]

theorem onlySelected (R : Id → Id → Prop) {t : Nat} {x y : Id}
    (l : (env.run (select R)).linked t x y) : R x y ∨ R y x := by
  induction t with
  | zero => exact ((env.run _).no_links _ _ l).elim
  | succ t ih =>
    rcases (((env.run _).link_next _ _ _).mp l).2.1 with old | op
    · exact ih old
    obtain ⟨s,i,_,_,a⟩ := ((env.run _).opened_iff _ _ _).mp op
    rcases a with ⟨h,_⟩ | ⟨h,_⟩
    · exact .inl ((dial env R s x y).mp (List.mem_of_getElem? h)).2.2
    exact .inr ((dial env R s y x).mp (List.mem_of_getElem? h)).2.2

theorem noClose (ω : Randomness Id) (s : Nat) (x y : Id) :
    .unlink y ∉ (env.run ω).actions s x := by
  by_cases on : (env.run ω).online s x
  · have a := congrArg Prod.snd ((env.run ω).runs on)
    dsimp only [proto] at a
    simp [a,emit]
  simp [((env.run ω).sleeps on).2]

theorem trained (R : Id → Id → Prop) {s r : Nat} {x y : Id} {ω : Randomness Id}
    (pick : R x y) (c : (env.run ω).contact s x y) (time : s+Δ ≤ r)
    (av : ∀ t, s ≤ t → t ≤ r → (env.run ω).allowed t x y) :
    (env.run (select R)).linked r x y := by
  let E := env.run (select R)
  have a : ∀ t, s ≤ t → t ≤ r → E.allowed t x y :=
    fun t l h => (env.allowed_is_fixed ω _ _ _ _).mp (av t l h)
  have on := (E.allowed_online (a s le_rfl (by omega))).1
  have ev := (E.told_contact _ _ _).mpr ⟨on,(env.contact_is_fixed ω _ _ _ _).mp c⟩
  have mem : y ∈ E.memory (s+1) x := by
    have b := congrArg Prod.fst (E.runs on)
    dsimp only [proto] at b
    rw [b]
    exact List.mem_dedup.mpr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,ev,by simp [learn]⟩)))
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ((dial env R s x y).mpr ⟨on,mem,pick⟩)
  obtain ⟨d,l,h,f⟩ := E.asked_opens hi (fun t lo up => ⟨a t lo (by omega),trivial⟩)
  have op := (E.opened_iff d x y).mpr ⟨s,i,l,h,.inl ⟨hi,f,trivial⟩⟩
  suffices ∀ t, d ≤ t → t ≤ r → E.linked t x y from this _ (by omega) le_rfl
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro lo up
    refine (E.link_next _ _ _).mpr ⟨a _ (by omega) up,?_,noClose env _ _ _ _,noClose env _ _ _ _⟩
    by_cases eq : d = t+1
    · exact .inr (eq ▸ op)
    exact .inl (ih (by omega) (by omega))

/-- At the first possible maturity after a reset, only introductions at
wake and selected historical links can cross a cut. -/
theorem windowCut {T s : Nat} {ω : Randomness Id} (C : Id → Prop) (R : Id → Id → Prop)
    (off : ∀ x, C x → ¬ (env.run ω).online s x)
    (closed : ∀ x y, (env.run ω).contact (s+1) x y → (C x ↔ C y))
    (internal : ∀ x y, R x y → (∀ t, s+1 ≤ t → t ≤ s+1+T → (env.run ω).allowed t x y) → (C x ↔ C y))
    {t : Nat} {x y : Id} (b : (env.run (select R)).Bonded T t x y)
    (lo : s < t) (hi : t ≤ s+1+T) : C x ↔ C y := by
  let E := env.run (select R)
  have out {z} (on : E.online s z) : ¬ C z := fun h =>
    off z h ((env.online_is_fixed _ ω _ _).mp on)
  induction b with
  | self => rfl
  | @contact r u v c a =>
    by_cases h : s < r
    · have eq : r = s+1 := by omega
      subst r
      exact closed _ _ ((env.contact_is_fixed _ ω _ _ _).mp c)
    have e := a s (by omega) (by omega)
    exact iff_of_false (out (E.allowed_online e).1) (out (E.allowed_online (E.allowed_symm e)).1)
  | @back r u v i l _ _ _ av =>
    by_cases h : s < i
    case neg =>
      have e := av s (by omega) (by omega)
      exact iff_of_false (out (E.allowed_online e).1) (out (E.allowed_online (E.allowed_symm e)).1)
    have eq : i = s+1 := by omega
    subst i
    rcases onlySelected env R l with p | p
    · exact internal _ _ p (fun t a b => (env.allowed_is_fixed _ ω _ _ _).mp (av t a b))
    exact (internal _ _ p (fun t a b => (env.allowed_is_fixed _ ω _ _ _).mp (E.allowed_symm (av t a b)))).symm
  | @keep r u v old _ _ ih =>
    by_cases h : s < r
    · exact ih h (by omega)
    have eq : r = s := by omega
    subst r
    exact iff_of_false (out old.onlineLeft) (out old.symm.onlineLeft)
  | symm _ ih => exact (ih lo hi).symm
  | trans _ _ i j => exact (i lo hi).trans (j lo hi)

theorem resetCut {T s : Nat} {ω : Randomness Id} (C : Id → Prop) (R : Id → Id → Prop)
    (off : ∀ x, C x → ¬ (env.run ω).online s x)
    (closed : ∀ x y, (env.run ω).contact (s+1) x y → (C x ↔ C y))
    (internal : ∀ x y, R x y → (C x ↔ C y))
    {t : Nat} {x y : Id} (b : (env.run (select R)).Bonded T t x y)
    (lo : s < t) (hi : t ≤ s+1+T) : C x ↔ C y :=
  windowCut env C R off closed (fun i j r _ => internal i j r) b lo hi

def transient (ω : Randomness Id) (S T : Nat) (i j : Id) : Prop :=
  ¬ ∀ t, S ≤ t → t ≤ S+T → (env.run ω).allowed t i j

/-- Prerequisites invisible to every reset cut. Stable pairs within a
wake-contact component are safe too, even if they do create new returns. -/
def neutral (ω : Randomness Id) (S T : Nat) (i j : Id) : Prop :=
  transient env ω S T i j ∨ ∀ C : Id → Prop,
    (∀ x, C x → ¬ (env.run ω).online (S-1) x) →
    (∀ x y, (env.run ω).contact S x y → (C x ↔ C y)) → (C i ↔ C j)

def pad (ω : Randomness Id) (S T : Nat) (R : Id → Id → Prop) (i j : Id) : Prop :=
  R i j ∨ neutral env ω S T i j

theorem neutralCut {T s : Nat} {ω : Randomness Id} (C : Id → Prop) (R : Id → Id → Prop)
    (off : ∀ x, C x → ¬ (env.run ω).online s x)
    (closed : ∀ x y, (env.run ω).contact (s+1) x y → (C x ↔ C y))
    (internal : ∀ x y, R x y → ¬ neutral env ω (s+1) T x y → (C x ↔ C y))
    {t : Nat} {x y : Id} (b : (env.run (select R)).Bonded T t x y)
    (lo : s < t) (hi : t ≤ s+1+T) : C x ↔ C y := by
  refine windowCut env C R off closed ?_ b lo hi
  intro i j r a
  by_cases h : neutral env ω (s+1) T i j
  · exact (h.resolve_left (fun g => g a)) C off closed
  exact internal i j r h

theorem paddedCut {T s : Nat} {ω : Randomness Id} (C : Id → Prop) (R : Id → Id → Prop)
    (off : ∀ x, C x → ¬ (env.run ω).online s x)
    (closed : ∀ x y, (env.run ω).contact (s+1) x y → (C x ↔ C y))
    (internal : ∀ x y, R x y → (C x ↔ C y))
    {t : Nat} {x y : Id} (b : (env.run (select (pad env ω (s+1) T R))).Bonded T t x y)
    (lo : s < t) (hi : t ≤ s+1+T) : C x ↔ C y :=
  neutralCut env C _ off closed (fun i j r a => internal i j (r.resolve_right a)) b lo hi

/-- A returning training pair cannot be withdrawn at maturity+1, even
on a different outcome joining an arbitrarily large chain. -/
theorem protectReturn {k T n₀ a f pct s r p : Nat} {W : Nat → Nat}
    (adm : env.Admissible k T n₀ a f pct W) {ω : Randomness Id}
    {x y : Id} (C : Id → Prop) (cx : C x) (cy : C y)
    (small : ∃ n < n₀, AtMost n C)
    (off : ∀ z, C z → ¬ (env.run ω).online s z)
    (closed : ∀ u v, (env.run ω).contact (s+1) u v → (C u ↔ C v))
    (c : (env.run ω).contact p x y) (time : p+Δ ≤ r)
    (av : ∀ t, p ≤ t → t ≤ r → (env.run ω).allowed t x y)
    (gap : r < s) (sleep : ∀ t, r < t → t ≤ s → ¬ (env.run ω).online t y)
    (back : ∀ t, s+1 ≤ t → t ≤ s+1+T → (env.run ω).allowed t x y) :
    ∀ b, (env.run b).allowed (s+1+T+1) x y := by
  let R := fun u v => u = x ∧ v = y
  have internal : ∀ u v, R u v → (C u ↔ C v) := by
    rintro u v ⟨rfl,rfl⟩
    exact iff_of_true cx cy
  have out : ∀ t, r < t → t ≤ s → ¬ (env.run (select R)).online t y :=
    fun t l h on => sleep t l h ((env.online_is_fixed _ ω _ _).mp on)
  apply env.protectedAcrossBits adm ((env.run ω).allowed_online (av p le_rfl (by omega))).2
  obtain ⟨n,lt,h⟩ := small
  refine ⟨select R,.back (trained env R ⟨rfl,rfl⟩ c time av) (by omega)
    (fun t l h => out t l (by omega)) (out _ (by omega) (by omega))
    (fun t l h => (env.allowed_is_fixed ω _ _ _ _).mp (back t l h)),n,lt,?_⟩
  intro L nd all
  exact h L nd (fun z hz => (resetCut env C R off closed internal (all z hz)
    (by omega) le_rfl).mp cy)

end
end Mesh.Replay
