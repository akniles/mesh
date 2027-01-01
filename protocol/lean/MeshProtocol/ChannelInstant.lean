import MeshProtocol.ChannelTriple
import MeshProtocol.ChannelTrio
/-! Parent: exact onset and zero-window success, without using a common sample across centres. -/
namespace Mesh.Channel.Flood
variable {I : Type} {T n pct t : Nat}
theorem exactEdge (F : Run (agent (I:=I)) 1 T) {x y : I} (l : 0 < T) (h : T ≤ t)
    (a : Learned F (t-T) x y) (dir : Stable F (t-T) t x y) : F.linked t x y := by
  obtain ⟨d,i,j,e⟩ := stableRecent F a dir (t:=t) (by omega) (by omega)
  have : d = t := by omega
  exact this ▸ e

namespace Triple
variable (F : Run (agent (I:=Fin 3)) 1 T)
theorem exactPath (small : F.toTrace.SmallSurvive n) (hn : 3 < n)
    (dense : F.toTrace.DenseCuts T pct) (hp : 50 < pct) (l : 0 < T)
    {x y : Fin 3} (b : F.bond t x y) : Path (F.linked t) x y ∧ Execution.Within (F.linked t) 2 x y := by
  by_cases ne : x = y
  · subst y; exact ⟨.here _,.here _ _⟩
  have obl := (F.bonds _ _ _).mp b
  obtain ⟨h,z,xz,bz,hz⟩ := neighbor F small hn obl ne
  obtain ⟨_,w,yw,bw,hw⟩ := neighbor F small hn (.symm obl) (Ne.symm ne)
  have e := exactEdge F l h hz (stable F dense hp bz xz)
  have g := exactEdge F l h hw (stable F dense hp bw yw)
  have f := (F.transport.2.2.1 _ _ _ g).2.2.2
  by_cases a : z = y
  · subst z; exact ⟨.single e,.next (.here 1 _) e⟩
  by_cases c : w = x
  · subst w; exact ⟨.single f,.next (.here 1 _) f⟩
  have eq : z = w := by omega
  subst w
  exact ⟨.next (.single e) f,.next (.next (.here 0 _) e) f⟩

theorem instant (small : F.toTrace.SmallSurvive n) (hn : 3 < n)
    (dense : F.toTrace.DenseCuts T pct) (hp : 50 < pct) (l : 0 < T) (H : Nat) :
    F.toTrace.Success 0 H (fun _ => 0) (fun _ => 2) := by
  have p := fun {i x y} (b : F.bond i x y) => exactPath F small hn dense hp l b
  refine ⟨⟨fun _ _ _ _ b _ => (p b).1,?_⟩,?_⟩
  · intro s x y _ b
    exact ⟨s,by omega,by omega,(p (b s (by omega) (by omega))).1⟩
  · intro m s x y _ _ b
    exact ⟨s,Nat.le_refl _,Nat.le_refl _,(p (b s (Nat.le_refl _) (Nat.le_refl _))).2⟩

open Sync Run in
theorem boundary (ω : Tape (Fin 3)) (H : Nat) :
    let E := Sync.run Trio.plan agent ω
    E.Admissible 2 4 1 0 51 (fun _ => 3) ∧ ¬ E.bond 5 0 2 ∧ E.bond 6 0 2 ∧
    Path (E.linked 6) 0 2 ∧ E.toTrace.Success 0 H (fun _ => 0) (fun _ => 2) := by
  obtain ⟨a,h,b,_⟩ := Trio.realized ω
  exact ⟨a,h,b,(exactPath _ a.2.2.2.2.1 (by decide) a.2.2.2.1 (by decide) (by decide) b).1,
    instant _ a.2.2.2.2.1 (by decide) a.2.2.2.1 (by decide) (by decide) H⟩
end Triple
end Mesh.Channel.Flood
