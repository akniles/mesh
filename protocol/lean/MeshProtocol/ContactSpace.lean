import MeshProtocol.Retention
namespace Mesh.Algorithm.Space
open Execution
set_option linter.unusedSectionVars false
variable {Id : Type} [DecidableEq Id] {p : Params} {t : Nat}

def Still (p : Params) (bits : Nat → Bool) := ∀ i : Fin p.ℓ,
  allTrue (shift bits (i.val * p.τexp)) p.τexp = false

theorem refresh {bits} (s : Still p bits) (i) (m : Mem Id p) (h : Y t m) :
    Y t (refreshSlot bits i m).1 ∧ Clean (refreshSlot bits i m) := by
  unfold refreshSlot; split <;> simp [s i,h,Clean]

theorem launch (bits i) (m : Mem Id p) (h : Y t m) :
    Y t (launchSlot bits i m).1 ∧ Clean (launchSlot bits i m) := by
  unfold launchSlot; split
  · split <;> exact ⟨h,by simp [Clean]⟩
  exact ⟨h,by simp [Clean]⟩

theorem house (lt : t < p.timeout) (m : Mem Id p) (h : Y t m) :
    Y (t+1) (housekeeping m).1 ∧ Clean (housekeeping m) := by
  refine ⟨⟨ages h.1,ages h.2⟩,?_⟩
  intro u
  simp only [housekeeping,List.mem_append,List.mem_map]
  rintro (⟨x,hx,eq⟩|hp)
  · cases eq; exact hx.elim (fresh h.2 lt _) (fresh h.1 lt _)
  split at hp <;> simp at hp

theorem chain {r : Out Id p} {s : Nat} {f : Mem Id p → Out Id p}
    (hr : Y t r.1 ∧ Clean r) (hf : ∀ m, Y t m → Y s (f m).1 ∧ Clean (f m)) :
    Y s (r.then f).1 ∧ Clean (r.then f) := by
  obtain ⟨a,b⟩ := hf _ hr.1
  exact ⟨a,fun u hu => (List.mem_append.mp hu).elim (hr.2 u) (b u)⟩

variable [Fintype Id] {Δ k T H : Nat} (E : Execution (protocol (Id := Id) p) Δ)
  (few : E.FewChanges k T) (pos : 0 < T) (cap : budget k H < p.linkCap)
  (life : H ≤ p.timeout) (still : ∀ r < H, ∀ v, Still p (E.bits r v))
include few pos cap life still

theorem tick (lt : t < H) (v : Id) (h : Y t (E.memory t v)) :
    Y (t+1) (E.memory (t+1) v) ∧ ∀ u, .unlink u ∉ E.actions t v := by
  by_cases on : E.online t v
  · change Y (t+1) (E.memory (t+1) v, E.actions t v).1 ∧ Clean (E.memory (t+1) v,E.actions t v)
    rw [E.runs on]
    change Y (t+1) (step p _ _ _).1 ∧ Clean (step p _ _ _)
    unfold step
    refine chain (chain (t := t) (chain (t := t) (chain (t := t) ?_ ?_) ?_) ?_) (house (lt_of_lt_of_le lt life))
    · let I := fun m : Mem Id p => Y t m ∧ U m ∧ Good (E.Knows t v) v m
      have init : I (E.memory t v) := ⟨h,runU E t v,before E t v⟩
      suffices z : I (runAll (fun e m => onEvent m e) (E.events t v) (E.memory t v)).1 ∧
          Clean (runAll (fun e m => onEvent m e) (E.events t v) (E.memory t v)) from ⟨z.1.1,z.2⟩
      apply batch _ _ init
      intro e he m hm
      obtain ⟨a,b⟩ := handle e m hm.1 (vacancy E few pos cap lt.le hm.2.1 hm.2.2)
      exact ⟨⟨a,event e m hm.2.1,(onEvent_safe (inputs E t v e he) hm.2.2).good⟩,b⟩
    · exact batch (fun w _ => walk _ w)
    · exact batch (fun i _ => refresh (still t lt v) i)
    · exact batch (fun i _ => launch _ i)
  rw [(E.sleeps on).1,(E.sleeps on).2]
  exact ⟨⟨fun i e he => Nat.le_succ_of_le (h.1 i e he),fun i e he => Nat.le_succ_of_le (h.2 i e he)⟩,by simp⟩

theorem keep (lt : t < H) (v u : Id) : .unlink u ∉ E.actions t v := by
  apply (tick E few pos cap life still lt v _).2 u
  induction t with
  | zero => rw [E.start]; constructor <;> intro i e he <;> contradiction
  | succ t ih => exact (tick E few pos cap life still (by omega : t < H) v (ih (by omega))).1

theorem merge (stable : E.StableContacts T) (delay : Δ ≤ T) {u v : Id}
    (c : E.contact t u v) (due : t + T ≤ H) : E.linked (t+T) u v := by
  apply contactDeadline E stable c delay
  · intro r _ le
    exact .inr (vacancy E few pos cap (by omega : r ≤ H) (runU E r v) (before E r v))
  intro r _ lt
  exact ⟨keep E few pos cap life still (by omega : r < H) u v,
    keep E few pos cap life still (by omega : r < H) v u⟩
omit few pos cap life still in
/-- Deterministic direct-contact subcase. No restriction on tapes, but no list payload either. -/
theorem direct {n₀ a f pct : Nat} {W : Nat → Nat}
    (adm : E.Admissible k T n₀ a f pct W) (pos : 0 < T) (delay : Δ ≤ T)
    (cap : budget k H < p.linkCap) (life : H ≤ p.timeout) (zero : p.ℓ = 0)
    {u v : Id} (c : E.contact t u v) (due : t + T ≤ H) :
    E.Bonded T (t+T) u v ∧ E.linked (t+T) u v := by
  have stable := adm.2.2.2.2.2.2.1
  refine ⟨.contact c (stable t u v c),merge E adm.1 pos cap life ?_ stable delay c due⟩
  intro r _ x i
  have := i.isLt
  omega
end Mesh.Algorithm.Space
