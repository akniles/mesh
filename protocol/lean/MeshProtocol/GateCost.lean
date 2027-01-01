import MeshProtocol.Indirect
import Mathlib.Analysis.SpecificLimits.Basic

namespace Mesh.Replay
open MeasureTheory Filter Execution
open scoped ENNReal Topology
noncomputable section
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T : Nat}

/-- Parent: mergeBudget. Count all possible directed retries, even ones never issued. -/
def Ready (env : Environment (proto Id q) Δ) (H : Nat) (b : Randomness Id) :=
  ∀ s < H, ∀ x y : Id, gate q ((env.run b).bits s x) y = true

def coin := ProbabilityTheory.bernoulliMeasure true false ⟨1/2, by constructor <;> norm_num⟩

theorem block (env : Environment (proto Id q) Δ) (s : Nat) (x y : Id) :
    randomBits Id {b | gate q ((env.run b).bits s x) y ≠ true} ≤ coin {false} ^ (q+1) := by
  let f : ℕ ↪ ℕ × Id × ℕ := ⟨fun j => (s,x,Nat.pair (Fintype.equivFin Id y).val j), by
    intro i j h
    simpa using congrArg (fun z : ℕ × Id × ℕ => (Nat.unpair z.2.2).2) h⟩
  let I := (Finset.range (q+1)).map f
  refine le_trans (measure_mono (t := Set.pi (↑I) (fun _ => ({false} : Set Bool))) ?_) ?_
  · intro b hb i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    simp only [Set.mem_singleton_iff,Bool.eq_false_iff]
    intro h
    apply hb
    exact List.any_eq_true.mpr ⟨j,List.mem_range.mpr (Finset.mem_range.mp hj),by
      rw [env.bits_are_used]; exact h⟩
  unfold randomBits
  rw [Measure.infinitePi_pi _ (by intro i _; exact measurableSet_singleton false)]
  simp [I,coin]

theorem allBlocks (env : Environment (proto Id q) Δ) (H : Nat) :
    randomBits Id {b | ¬ Ready env H b} ≤
      (Fintype.card (Fin H × Id × Id) : ℝ≥0∞) * coin {false} ^ (q+1) := by
  let B := fun i : Fin H × Id × Id => {b | gate q ((env.run b).bits i.1 i.2.1) i.2.2 ≠ true}
  refine le_trans (measure_mono (t := ⋃ i, B i) ?_) ((measure_iUnion_le B).trans ?_)
  · intro b hb
    by_contra miss
    exact hb fun s lt x y => Classical.byContradiction fun h => miss (Set.mem_iUnion.mpr ⟨(⟨s,lt⟩,x,y),h⟩)
  rw [tsum_fintype]
  exact (Finset.sum_le_sum (fun i _ => block env i.1 i.2.1 i.2.2)).trans (by simp)

theorem chooseBlock (Id : Type) [Fintype Id] [DecidableEq Id] (H Δ : Nat)
    {ε : ℝ≥0∞} (pos : 0 < ε) : ∃ q, ∀ env : Environment (proto Id q) Δ,
    randomBits Id {b | ¬ Ready env H b} ≤ ε := by
  have small : coin {false} < 1 := by
    unfold coin
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)]
    rw [ENNReal.coe_lt_one_iff]
    change (1 - 1/2 : ℝ) < 1
    norm_num
  let N : ℝ≥0∞ := Fintype.card (Fin H × Id × Id)
  have lim := ENNReal.Tendsto.const_mul (a := N)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one small) (.inr (ENNReal.natCast_ne_top _))
  rw [mul_zero] at lim
  obtain ⟨n,h⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds pos))
  exact ⟨n, fun env => (allBlocks env H).trans (h (n+1) (by omega)).le⟩

def Matures (E : Execution (proto Id q) Δ) (T H : Nat) :=
  ∀ s, s+T < H → ∀ x y, (E.contact s x y ∨ ∃ r ≤ s, E.linked r x y) →
    (∀ i, s ≤ i → i ≤ s+T → E.allowed i x y) → E.linked (s+T) x y

theorem Ready.matures {env : Environment (proto Id q) Δ} {b : Randomness Id}
    (ok : Ready env H b) (delay : Δ ≤ T) : Matures (env.run b) T H := by
  intro s due x y h av
  refine enabled env ?_ (ok s (by omega) x y) (by omega) av
  rcases h with c|⟨r,l,old⟩
  · exact remembered env c ((env.run b).allowed_online (av s le_rfl (by omega))).1 le_rfl
  exact retainID env (stored (env.run b) old).2 l

theorem mergeBudget (Id : Type) [Fintype Id] [DecidableEq Id] (H Δ : Nat)
    {ε : ℝ≥0∞} (pos : 0 < ε) {k T n₀ a f pct : Nat} (time : 0 < T) (delay : Δ ≤ T)
    (quiet settle distance : Nat → Nat) : ∃ q, ∀ env : Environment (proto Id q) Δ,
    env.Admissible k T n₀ a f pct quiet →
    (∀ b, (env.run b).NoGuessing ∧ (env.run b).WithinLimits (wordBits Id H) T H
      (price k H T quiet settle distance)) ∧
    randomBits Id {b | ¬ Matures (env.run b) T H} ≤ ε := by
  obtain ⟨q,h⟩ := chooseBlock Id H Δ pos
  refine ⟨q,fun env adm => ⟨fun b => limits (env.run b) (adm b).1 time H quiet settle distance,?_⟩⟩
  apply le_trans _ (h env)
  exact measure_mono (fun b bad ok => bad (Ready.matures ok delay))
end
end Mesh.Replay
