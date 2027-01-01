import MeshProtocol.ChannelContract

namespace Mesh.Channel.Trace
variable {Id Addr : Type} (E : Trace Id Addr) (T : Nat)

/-- An upper bound, not a local oracle. Forgetting is ignored. A received
address has to come from a sender who already had it at send time. -/
inductive Source : Nat → Id → Id → Addr → Prop
  | own : E.online t v → Source t v v (E.addr t v)
  | channel : E.ChannelAt T t u v → Source t u v (E.addr t v)
  | ordinary : E.linked t u v → Source t u v (E.addr t v)
  | retain : Source t u v a → Source (t+1) u v a
  | packet : Source s w v a → s < t → (E.linked s w u ∨ E.ChannelAt T s w u) → Source t u v a

/-- Obligation for the indexed execution layer, NOT an admissibility clause.
A retained edge has the preceding link; a new one needs a causal dial. -/
def Causal := ∀ t u v, E.linked t u v →
  (∃ r, t = r+1 ∧ E.linked r u v) ∨
  ∃ r a, (E.Source T r u v a ∧ E.Handshake r t u v a) ∨
    (E.Source T r v u a ∧ E.Handshake r t v u a)

variable {E T} {s d : Nat} {x : Id} {a : Addr}

/-- Parent: isolatedReturn. Even delayed messages originating before the
return cannot disclose a fresh address. The owner itself is exempt. -/
theorem noLeak (tr : E.Transport T)
    (fresh : ∀ t, t < s → E.online t x → E.addr t x ≠ a)
    (closed : ∀ t, s ≤ t → t ≤ d → ∀ u, ¬ E.ChannelAt T t x u ∧ ¬ E.linked t x u)
    {t : Nat} {u : Id} (src : E.Source T t u x a) (ht : t ≤ d) : u = x ∧ s ≤ t := by
  induction src with
  | own onl => exact ⟨rfl,Nat.le_of_not_gt fun h => fresh _ h onl rfl⟩
  | @channel t u v edge =>
    have st := Nat.le_of_not_gt fun h => fresh t h (tr.2.2.2.1 _ _ _ edge).2.2 rfl
    obtain ⟨p,hp,hi,or⟩ := edge
    exact ((closed t st ht u).1 ⟨p,hp,hi,or.symm⟩).elim
  | @ordinary t u v edge =>
    have f := tr.2.2.1 _ _ _ edge
    have st := Nat.le_of_not_gt fun h => fresh t h f.2.2.1 rfl
    exact ((closed t st ht u).2 f.2.2.2).elim
  | retain _ ih =>
    obtain ⟨eq,lo⟩ := ih fresh closed (by omega)
    exact ⟨eq,by omega⟩
  | @packet r w v b t u _ lt path ih =>
    obtain ⟨eq,lo⟩ := ih fresh closed (by omega)
    rw [eq] at path
    have h := closed _ lo (by omega) u
    exact (path.elim h.2 h.1).elim

/-- Parent: first path on a historical return. The only possible initiation
is *toward* x. No old link, cache, or packet can bootstrap that direction. -/
theorem isolatedReturn (tr : E.Transport T) (causal : E.Causal T)
    (gap : ∀ r, r+1 = s → ¬ E.online r x)
    (fresh : ∀ t, t < s → E.online t x → E.addr t x ≠ a)
    (current : ∀ t, s ≤ t → t ≤ d → E.addr t x = a)
    (quiet : ∀ t, s ≤ t → t ≤ d → ∀ u, ¬ E.ChannelAt T t x u ∧ ¬ E.dial t x u) :
    ∀ t, s ≤ t → t ≤ d → ∀ u, ¬ E.linked t x u := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro st td u edge
    rcases causal t x u edge with ⟨r,rfl,old⟩ | ⟨r,b,openPair⟩
    · have lo : s ≤ r := by
        apply Nat.le_of_not_gt
        intro h
        exact gap r (by omega) (tr.2.2.1 _ _ _ old).2.1
      exact ih r (by omega) lo (by omega) u old
    have start : ∀ {y z}, (y = x ∨ z = x) → E.Handshake r t y z b → s ≤ r := by
      intro y z eq hs
      apply Nat.le_of_not_gt
      intro h
      have g := tr.2.1 _ _ _ (hs.2.2 (s-1) (by omega) (by omega))
      rcases eq with rfl | rfl
      · exact gap (s-1) (by omega) g.2.1
      · exact gap (s-1) (by omega) g.2.2
    rcases openPair with ⟨_,hs⟩ | ⟨src,hs⟩
    · have hrt := hs.1
      exact (quiet r (start (.inl rfl) hs) (by omega) u).2 (hs.2.2 r (Nat.le_refl _) (by omega))
    have lo := start (.inr rfl) hs
    have rt := hs.1
    have eq := hs.2.1.symm.trans (current r lo (by omega))
    subst b
    have same := noLeak (d := r) tr fresh (fun i l h v =>
      ⟨(quiet i l (by omega) v).1,ih i (by omega) l (by omega) v⟩) src (Nat.le_refl _)
    exact (tr.2.2.1 _ _ _ edge).1 same.1.symm

/-- A stable incoming direction keeps the session alive but does not
publish its descriptor. Test the first deadline independently of R. -/
theorem missedReturn (tr : E.Transport T) (causal : E.Causal T)
    {u : Id} {H R : Nat} (time : s+T < H)
    (gap : ∀ r, r+1 = s → ¬ E.online r x)
    (fresh : ∀ t, t < s → E.online t x → E.addr t x ≠ E.addr s x)
    (incoming : E.Direction s (s+T) u x)
    (quiet : ∀ t, s ≤ t → t ≤ s+T → ∀ v, ¬ E.ChannelAt T t x v ∧ ¬ E.dial t x v)
    (due : E.bond (s+T) u x) (new : ¬ E.bond (s+T-1) u x) : ¬ E.Recovery R H := by
  have online : ∀ t, s ≤ t → t ≤ s+T → E.online t x :=
    fun t l h => (tr.2.1 _ _ _ (incoming t l h)).2.2
  have same : ∀ t, s ≤ t → t ≤ s+T → E.addr t x = E.addr s x := by
    intro t
    induction t with
    | zero => intro l _; rw [show s = 0 by omega]
    | succ t ih =>
      intro l h
      by_cases eq : s = t+1
      · rw [eq]
      · exact (tr.1 t x (online t (by omega) (by omega)) (online _ l h)).symm.trans
          (ih (by omega) (by omega))
  have iso := isolatedReturn tr causal gap fresh same quiet (s+T) (by omega) (Nat.le_refl _)
  have ne := (tr.2.1 _ _ _ (incoming s (Nat.le_refl _) (by omega))).1
  intro good
  have path := good.1 _ _ _ time due (.inr new)
  cases path with
  | here => exact ne rfl
  | next _ edge => exact iso _ (tr.2.2.1 _ _ _ edge).2.2.2

end Mesh.Channel.Trace
