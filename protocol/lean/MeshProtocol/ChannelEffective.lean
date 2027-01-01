import MeshProtocol.ChannelRun

namespace Mesh.Channel.Effective
variable {Id M : Type} {P : Machine Id Unit M} {Δ T : Nat}

/-- Address resolution belongs to dialability. There is no second address gate. -/
theorem addressMatch (E : Run P Δ T) (s : Nat) (v : Id) (a : Unit) :
    E.addr s v = a := Subsingleton.elim _ _

end Mesh.Channel.Effective
