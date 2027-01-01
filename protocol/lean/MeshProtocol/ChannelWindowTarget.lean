import MeshProtocol.ChannelContract
namespace Mesh.Channel.Trace
variable {Id Addr : Type} (E : Trace Id Addr)

def WindowRecovery (T R H : Nat) :=
  ∀ d u v, d < H → E.bond d u v → (d = 0 ∨ ¬ E.bond (d-1) u v) →
    ∃ a, d-T ≤ a ∧ a ≤ d ∧ Path (E.linked a) u v ∧
      ∀ s, a ≤ s → s+R < H → E.Continuous d (max d (s+R)) u v →
        ∃ r, s ≤ r ∧ r ≤ s+R ∧ Path (E.linked r) u v

def WindowSuccess (T R H : Nat) (S L : Nat → Nat) :=
  E.WindowRecovery T R H ∧ E.ShortWindows R H S L

theorem exact_suffices {T R H : Nat} (h : E.Recovery R H) : E.WindowRecovery T R H := by
  intro d u v hd hb hfirst
  refine ⟨d, Nat.sub_le _ _, Nat.le_refl _, h.1 d u v hd hb hfirst, ?_⟩
  intro s hs hi hc
  exact h.2 s u v hi (fun t lo up => hc t (Nat.le_trans hs lo) (Nat.le_trans up (Nat.le_max_right _ _)))
end Mesh.Channel.Trace
