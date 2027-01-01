import MeshProtocol.ChannelRealize
namespace Mesh.Channel.Trial.Star
noncomputable section
local notation "N" => Fin 3

def up (t : Nat) (u : N) := u ≠ 2 ∨ (2 ≤ t ∧ t ≠ 5)

def base : Trace N Nat where
  online := up
  addr t u := if u = 2 ∧ 6 ≤ t then 1 else 0
  intro t u v := (t = 0 ∧ u = 0 ∧ v = 1) ∨ (t = 2 ∧ u = 0 ∧ v = 2)
  dial t u v := u < v ∧ up t u ∧ up t v
  linked t u v := (1 ≤ t ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
    (3 ≤ t ∧ t ≤ 4 ∧ ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))
  bond _ _ _ := False

theorem chan (t : Nat) (u v : N) : base.ChannelAt 2 t u v ↔
    (t ≤ 2 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
    (2 ≤ t ∧ t ≤ 4 ∧ ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0))) := by
  simp only [Trace.ChannelAt,base]
  constructor
  · rintro ⟨s,a,b,c⟩; omega
  · rintro (h|h)
    · exact ⟨0,by omega,by omega,by omega⟩
    · exact ⟨2,by omega,by omega,by omega⟩

theorem stepDir (t : Nat) (u v : N) : base.Direction t (t+1) u v ↔
    base.dial t u v ∧ base.dial (t+1) u v := by
  constructor
  · exact fun h => ⟨h t (by omega) (by omega),h (t+1) (by omega) (by omega)⟩
  · intro h i a b
    rcases show i = t ∨ i = t+1 by omega with rfl|rfl
    · exact h.1
    · exact h.2

set_option maxHeartbeats 1000000 in
def plan : Plan N Nat 2 where
  toTrace := base
  nodes := [0,1,2]
  all := by intro i; simp; omega
  role u := decide (u = 2)
  stable := by intro t u a b; simp only [base,up] at *; split <;> split <;> omega
  directs := by intro t u v h; exact ⟨Fin.ne_of_lt h.1,h.2⟩
  channels := by intro t u v h; rw [chan] at h; simp only [base,up]; omega
  initial := by intro u v; simp [base]
  live := by intro t u v h; simp only [base,up] at *; omega
  update := by
    intro t u v
    rw [chan,chan,stepDir,stepDir]
    have cases3 (x : N) : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases cases3 u with rfl|rfl|rfl <;> rcases cases3 v with rfl|rfl|rfl <;>
      simp [base,up] <;> omega

abbrev tape := Nat → N → Nat → Bool
abbrev E (ω : tape) := plan.run ω

theorem failure (ω : tape) : ¬ ∃ R, (E ω).toTrace.Recovery R 9 := by
  apply (E ω).staleWake (s:=6) (u:=0) (x:=2) (by decide)
  · refine ⟨4,?_,by decide,?_,?_⟩
    · change base.linked 4 0 2; simp [base]
    · change ¬ up 5 2; simp [up]
    · intro t a b; change ¬ up t 2; simp [up]; omega
  · intro t h _; change base.addr t 2 ≠ base.addr 6 2; simp [base,h]
  · intro t a b; change base.dial t 0 2; simp [base,up]; omega
  · intro t a b v
    change ¬ base.ChannelAt 2 t 2 v ∧ ¬ base.dial t 2 v
    rw [chan]; simp only [base]; omega

theorem density (ω : tape) : (E ω).toTrace.DenseCuts 2 100 := by
  intro t v A B _ _ dis cover l _ all
  cases l with
  | nil => exact Nat.zero_le _
  | cons p ps =>
    obtain ⟨x,y⟩ := p
    obtain ⟨a,b,no⟩ := all (x,y) (by simp)
    have ne : x ≠ y := fun e => dis x a (e.symm ▸ b)
    have bx := ((E ω).bonds t v x).1 ((cover x).2 (.inl a))
    have by' := ((E ω).bonds t v y).1 ((cover y).2 (.inr b))
    have win := (E ω).window (((E ω).bonds t x y).2 (.trans (.symm bx) by')) ne
    exfalso; apply no
    rcases show x < y ∨ y < x by omega with h|h
    · left; intro i lo hi; exact ⟨h,win i hi (by omega)⟩
    · right; intro i lo hi; exact ⟨h,(win i hi (by omega)).symm⟩

theorem full (ω : tape) (x : N) : (E ω).toTrace.Obl 2 4 0 x := by
  rcases show x = 0 ∨ x = 1 ∨ x = 2 by omega with rfl|rfl|rfl
  · exact .self (show up 4 0 by simp [up])
  · have h : (E ω).toTrace.Obl 2 2 0 1 := .meet (s:=0) (.inl ⟨rfl,rfl,rfl⟩)
    exact .keep (.keep h (by change up 3 0; simp [up]) (by change up 3 1; simp [up]))
      (by change up 4 0; simp [up]) (by change up 4 1; simp [up])
  · exact .meet (s:=2) (.inr ⟨rfl,rfl,rfl⟩)

theorem protect (ω : tape) : (E ω).toTrace.SmallSurvive 3 := by
  rintro t u v b ne ⟨n,lt,cap⟩
  by_cases eq : t = 4
  · subst t
    have bound := cap [0,1,2] (by decide) (fun x _ => ((E ω).bonds _ _ _).2
      (.trans (.symm (full ω v)) (full ω x)))
    change 3 ≤ n at bound; omega
  have h := (E ω).window b ne t (by omega) (by omega)
  change up t u ∧ up t v at h
  change up (t+1) u ∧ up (t+1) v
  unfold up at *; omega

end
end Mesh.Channel.Trial.Star
