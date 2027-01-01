import MeshProtocol.ChannelMatched
namespace Mesh.Channel.Flood.Half

theorem halfThree (F : Run (agent (I:=Fin 3)) 1 3)
    (a : F.Admissible 2 4 1 0 50 (fun _ => 3)) (t : Nat) (x y : Fin 3)
    (b : F.bond t x y) : Path (F.linked t) x y := by
  have h := recovery F a.2.2.2.2.1 (q:=3) (by decide) a.2.2.2.1 (by decide) (by decide)
    (by decide) (t+1) (fun _ _ _ _ v => Triple.cap F v)
  obtain ⟨i,l,u,p⟩ := h.2 t x y (by omega) (by
    intro j r w
    have eq : j = t := by omega
    rw [eq]; exact b)
  have : i = t := by omega
  exact this ▸ p

theorem four {I : Type} (F : Run (agent (I:=I)) 1 3)
    (a : F.Admissible 2 5 2 0 66 (fun _ => 3)) (size : ∀ t, F.toTrace.Size 4 t)
    (H : Nat) : F.toTrace.Recovery 0 H :=
  recovery F a.2.2.2.2.1 (q:=4) (by decide) a.2.2.2.1 (by decide) (by decide) (by decide) H
    (fun t _ => size t)
end Mesh.Channel.Flood.Half
