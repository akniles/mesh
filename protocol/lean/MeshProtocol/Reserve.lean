import MeshProtocol.Exchange
import MeshProtocol.Cone

namespace Mesh.Execution
variable {Id Msg Mem : Type} {P : Protocol Id Msg Mem} {Δ T k : Nat} (E : Execution P Δ)

def Introduced (a T : Nat) (v u : Id) :=
  ∃ s, a ≤ s ∧ s < a+T ∧ E.Near s v (.contact u)

theorem introductions (few : E.FewChanges k T) (a : Nat) (v : Id) :
    AtMost k (E.Introduced a T v) := by
  classical
  let time (u : Id) := if h : E.Introduced a T v u then Classical.choose h else 0
  apply (few a v).of_injective (fun u => (time u, Change.contact u))
  · simp
  intro u h
  simp only [time,dite_eq_left h]
  exact Classical.choose_spec h

/-- Genuine indexed completions, independent of event ordering and link direction. -/
def OtherOpen (a T : Nat) (v u : Id) :=
  ∃ s t i : Nat, a ≤ s ∧ s < a+T ∧ s < t ∧ t ≤ s+Δ ∧ ¬ E.Near s v (.contact u) ∧
    (((E.actions s v)[i]? = some (.link u) ∧ E.finish v s i = some t ∧ P.accepts (E.memory t u) v) ∨
     ((E.actions s u)[i]? = some (.link v) ∧ E.finish u s i = some t ∧ P.accepts (E.memory t v) u))

/-- A rolling T-tick reserve for newly linked peers: exact residual beyond the
external budget. The two origin windows include a dial at the earliest safe tick. -/
theorem reserveOverflow (few : E.FewChanges k T) (delay : Δ ≤ T) (a : Nat) (v : Id)
    (L : List Id) (nd : L.Nodup)
    (fresh : ∀ u ∈ L, ∃ t, a < t ∧ t ≤ a+T ∧ .linked u ∈ E.events t v)
    {h : Nat} (long : k+k+h < L.length) :
    ¬ AtMost h (fun u => E.OtherOpen (a-Δ) T v u ∨ E.OtherOpen a T v u) := by
  intro bound
  have ext : AtMost (k+k) (fun u => E.Introduced (a-Δ) T v u ∨ E.Introduced a T v u) := by
    intro l d all
    by_contra! big
    obtain ⟨u,m,x,y⟩ := (E.introductions few (a-Δ) v).exists_neither
      (E.introductions few a v) d big
    exact y ((all u m).resolve_left x)
  obtain ⟨u,m,noExt,noOther⟩ := ext.exists_neither bound nd long
  obtain ⟨_|t,lo,hi,ev⟩ := fresh u m
  · omega
  obtain ⟨l,old⟩ := (E.told_linked t v u).mp ev
  have op := E.opened_symm (((E.link_next t u v).mp l).2.1.resolve_left old)
  obtain ⟨s,i,lt,le,dial⟩ := (E.opened_iff _ _ _).mp op
  by_cases near : E.Near s v (.contact u)
  · apply noExt
    by_cases b : s < a
    · exact .inl ⟨s,by omega,by omega,near⟩
    exact .inr ⟨s,by omega,by omega,near⟩
  apply noOther
  by_cases b : s < a
  · exact .inl ⟨s,t+1,i,by omega,by omega,lt,le,near,dial⟩
  exact .inr ⟨s,t+1,i,by omega,by omega,lt,le,near,dial⟩

end Mesh.Execution

namespace Mesh.Algorithm
variable {Id : Type} [DecidableEq Id] [Fintype Id] {p : Params} {Δ T k : Nat}
  (E : Execution (protocol (Id := Id) p) Δ)

/-- Even internal completions are bounded by the symmetric cone at the last
possible dial, rather than at receipt. This estimate depends on the horizon. -/
theorem reserveBound (few : E.FewChanges k T) (pos : 0 < T) (delay : Δ ≤ T)
    (a : Nat) (v : Id) (L : List Id) (nd : L.Nodup)
    (fresh : ∀ u ∈ L, ∃ t, a < t ∧ t ≤ a+T ∧ .linked u ∈ E.events t v) :
    L.length ≤ k+k+Execution.budget k (a+T-1) := by
  have internal (u : Id) (r : Nat) (le : r ≤ a) (o : E.OtherOpen r T v u) :
      u ∈ E.cone (a+T-1) v := by
    obtain ⟨s,t,i,_,hi,_,_,_,act⟩ := o
    have know := (E.coneSafety (noGuessing E) s).2
    apply E.coneLater (s := s) _ (by omega)
    rcases act with act | act
    · exact know v u ((noGuessing E s v).1 u (List.mem_of_getElem? act.1))
    exact E.coneSym (know u v ((noGuessing E s u).1 v (List.mem_of_getElem? act.1)))
  by_contra! long
  apply E.reserveOverflow few delay a v L nd fresh long
  apply ((AtMost.of_list (E.cone (a+T-1) v)).weaken (E.coneBound few pos _ _)).mono
  intro u h
  exact h.elim (internal u _ (Nat.sub_le _ _)) (internal u _ le_rfl)

end Mesh.Algorithm
