import MeshProtocol.JoinWindow
import MeshProtocol.Example

namespace Mesh.Example

/-- The wake and nontrivial merge also satisfy both new clauses. -/
theorem joinedExample (quiet : Nat → Nat) :
    execution.Admissible 4 2 9 1 0 100 quiet ∧ execution.JoinWindow 2 9 ∧
    execution.Bonded 2 3 true false := by
  refine ⟨admissible quiet, ⟨?_, ?_⟩, Execution.Bonded.contact (s := 1) ⟨rfl,rfl,rfl⟩ (stableContacts 2 1 true false ⟨rfl,rfl,rfl⟩)⟩
  · exact fun _ _ => ⟨2, by omega, (AtMost.of_list [true,false]).mono fun x _ => by cases x <;> simp⟩
  intro s x y first _ t z _ _ second
  rcases first with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;>
    rcases second with ⟨_,h,e⟩|⟨_,h,e⟩ <;> simp_all

end Mesh.Example
