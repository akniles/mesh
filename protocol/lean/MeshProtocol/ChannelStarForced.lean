import MeshProtocol.ChannelStarScope
namespace Mesh.Channel.Trial.Star
local notation "N" => Fin 3
variable {M : Type} {P : Machine N Nat M} {Δ : Nat}

/-- Only external data fixed. In particular no constraint on the installed graph. -/
structure Inputs (F : Run P Δ 2) : Prop where
  online : F.online = base.online
  addr : F.addr = base.addr
  intro : F.intro = base.intro
  dial : F.dial = base.dial
  role : F.capable = plan.role
  breaks : ∀ t u v, ¬ F.broken t u v

theorem forced (F : Run P Δ 2) (h : Inputs F) : ¬ ∃ R, F.toTrace.Recovery R 9 := by
  rintro ⟨R,ok⟩
  have b : F.bond 4 0 2 := (F.bonds _ _ _).2 (.meet (s:=2) (by rw [h.intro]; exact .inr ⟨rfl,rfl,rfl⟩))
  have first : ¬ F.bond 3 0 2 := by
    intro p
    have m := (F.window p (by decide) 1 (by decide) (by decide)).2
    rw [h.online] at m; simp [base,up] at m
  have path := ok.1 4 0 2 (by decide) b (.inr first)
  have incident : ∃ u, F.linked 4 u 2 := by
    cases path with
    | next _ e => exact ⟨_,e⟩
  obtain ⟨u,e⟩ := incident
  have ne := (F.transport.2.2.1 4 u 2 e).1
  refine F.staleWake (s:=6) (u:=u) (x:=2) (by decide) ?_ ?_ ?_ ?_ ⟨R,ok⟩
  · refine ⟨4,e,by decide,?_,?_⟩
    · rw [h.online]; simp [base,up]
    · intro t a c; rw [h.online]; simp [base,up]; omega
  · intro t a _; rw [h.addr]; simp [base,a]
  · intro t a _; rw [h.dial]; simp only [base,up]; omega
  · intro t a _ v; unfold Trace.ChannelAt; rw [h.intro,h.dial]
    constructor
    · rintro ⟨i,_,hi,g⟩; simp only [base] at g; omega
    · simp only [base]; omega

theorem witness (q : Nat → Nat) (ω : tape) : Inputs (E ω) ∧ (E ω).bits = ω ∧
    (E ω).Admissible 7 3 3 0 100 q ∧ ¬ ∃ R, (E ω).toTrace.Recovery R 9 := by
  have h : Inputs (E ω) := ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ _ g => g⟩
  exact ⟨h,rfl,admissible ω q,forced _ h⟩
end Mesh.Channel.Trial.Star
