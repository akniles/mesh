import MeshProtocol.ChannelRun

namespace Mesh.Channel.Run
variable {Id Addr M : Type} {P : Machine Id Addr M} {Δ T : Nat} (E : Run P Δ T)

/-- Even a transitive nontrivial obligation requires both sessions throughout
its lookback. No assumption on density. -/
theorem window {t : Nat} {u v : Id} (bond : E.bond t u v) (ne : u ≠ v) :
    ∀ i, i ≤ t → t ≤ i+T → E.online i u ∧ E.online i v := by
  have ob := (E.bonds _ _ _).1 bond
  clear bond
  induction ob with
  | self _ => exact (ne rfl).elim
  | @meet s x y h =>
    intro i hi lo
    have g := E.channels i x y ⟨s,by omega,hi,.inl h⟩
    exact g.2
  | back h =>
    intro i hi lo
    rcases h.2 with a | a
    · exact (E.directs i _ _ (a i (by omega) hi)).2
    · exact And.symm (E.directs i _ _ (a i (by omega) hi)).2
  | keep _ l r ih =>
    intro i hi lo
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact ⟨l,r⟩
    · exact ih ne i (by omega) (by omega)
  | symm _ ih => exact fun i hi lo => (ih ne.symm i hi lo).symm
  | @trans t x y z _ _ left right =>
    by_cases xy : x = y
    · subst y; exact right ne
    by_cases yz : y = z
    · subst z; exact left ne
    exact fun i hi lo => ⟨(left xy i hi lo).1,(right yz i hi lo).2⟩

/-- No hypothesis about the current bond, its onset, or protocol behavior. -/
theorem staleWake {s H : Nat} {u x : Id} (time : s+T < H)
    (past : ∃ r, E.linked r u x ∧ r < s ∧ ¬ E.online (r+1) x ∧ ∀ t, r < t → t < s → ¬ E.online t x)
    (fresh : ∀ t, t < s → E.online t x → E.addr t x ≠ E.addr s x)
    (incoming : E.toTrace.Direction s (s+T) u x)
    (quiet : ∀ t, s ≤ t → t ≤ s+T → ∀ v, ¬ E.toTrace.ChannelAt T t x v ∧ ¬ E.dial t x v) :
    ¬ ∃ R, E.toTrace.Recovery R H := by
  have due := (E.bonds (s+T) u x).2 (.back ⟨past,.inl incoming⟩)
  obtain ⟨r,_,rs,off,asleep⟩ := past
  have dir := E.directs s u x (incoming s (Nat.le_refl _) (by omega))
  have earlier : r+1 < s := by
    by_cases e : r+1 = s
    · rw [e] at off; exact (off dir.2.2).elim
    omega
  have gap := asleep (s-1) (by omega) (by omega)
  have new : ¬ E.bond (s+T-1) u x := fun b =>
    gap (E.window b dir.1 (s-1) (by omega) (by omega)).2
  rintro ⟨R,h⟩
  exact Trace.missedReturn E.transport E.causal time
    (fun i eq => by rw [show i = s-1 by omega]; exact gap) fresh incoming quiet due new h

/-- Includes a packet sent at the very last safe tick. No internet direction needed. -/
theorem exchange {s r i : Nat} {u v : Id} {f : Frame Id Addr}
    (intro : E.intro s u v ∨ E.intro s v u) (lo : s ≤ r) (safe : r+Δ ≤ s+T)
    (sent : (E.acts r u)[i]? = some (.send v true f)) :
    ∃ t j, r < t ∧ t ≤ s+T ∧ E.arrival u r i = some (t,j) ∧
      (E.obs t v)[j]? = some (.receive u true f) := by
  obtain ⟨t,j,h⟩ := E.delivers u r i v true f sent (fun k a b =>
    show E.toTrace.ChannelAt T k u v from ⟨s,by omega,by omega,intro⟩)
  obtain ⟨_,_,_,_,lt,hi,_⟩ := E.arrives _ _ _ _ _ h
  exact ⟨t,j,lt,by omega,h,(E.receive _ _ _ _ _ _).2 ⟨r,i,sent,h⟩⟩

end Mesh.Channel.Run
