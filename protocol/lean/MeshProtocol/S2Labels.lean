import MeshProtocol.S2Count

namespace Mesh.S2.Calls.Labels
open Waves
abbrev Key := Nat × Nat
variable (f : Nat → Nat) (n q : Nat)
def tag (x : Nat) : Key := (x, f x)

def edge (x y : Key) := ∃ i j, x = tag f i ∧ y = tag f j ∧ adj n i j

theorem liftPath {i j : Nat} (h : Path (adj n) i j) :
    Path (edge f n) (tag f i) (tag f j) := by
  induction h with
  | here => exact .here
  | step _ e ih => exact .step ih ⟨_, _, rfl, rfl, e⟩

def network : Net Key where
  nodes := (line n).nodes.map (tag f)
  inhabited := by simp [line]
  edge := edge f n
  ends := by
    rintro _ _ ⟨i,j,rfl,rfl,e⟩
    obtain ⟨a,b,c⟩ := (line n).ends e
    exact ⟨List.mem_map_of_mem a, List.mem_map_of_mem b, fun h => c (congrArg Prod.fst h)⟩
  flip := by
    rintro _ _ ⟨i,j,rfl,rfl,e⟩
    exact ⟨j,i,rfl,rfl,(line n).flip e⟩
  connected := by
    intro x y a b
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp b
    exact liftPath f n ((line n).connected hi hj)

def schedule (keep : Nat → Prop) : World Key where
  live t z := z = tag f z.1 ∧ (plan n q keep).live t z.1
  earlier := fun le h => ⟨h.1, (plan n q keep).earlier le h.2⟩
  channel _ _ _ := False

theorem allowed {W k : Nat} (hq : W ≤ q) (hk : 1 ≤ k) (keep : Nat → Prop) :
    (schedule f n q keep).ArchivedBudget (network f n) W k := by
  intro v hv b
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  obtain ⟨l,cap,mem⟩ := budget n q k hk keep i hi b
  refine ⟨l.map (tag f), by simpa using cap, ?_⟩
  rintro _ ⟨j,z,e,rfl,adjacent⟩ live gone
  have eq : i = j := congrArg Prod.fst e
  subst j
  apply List.mem_map_of_mem
  exact mem z adjacent live.2 fun later => gone ⟨rfl,
    (plan n q keep).earlier (Nat.add_le_add_left hq b) later⟩

variable {State : Type} (M : Machine Key State) (init : Frame Key State)

def snapshot := M.run init (schedule f n q (fun _ => True)).live q

def Repairs (W k R : Nat) := ∀ keep, (schedule f n q keep).ArchivedBudget (network f n) W k →
  let r := M.trace init (schedule f n q keep).live
  (∀ t x y, r.edge t y x → r.edge t x y) ∧
  (∀ x y, (schedule f n q keep).live (q+1+R) x → (schedule f n q keep).live (q+1+R) y →
    ∃ i, q+1 ≤ i ∧ i ≤ q+1+R ∧ Path (r.edge i) x y)

theorem pairs {W k R x y : Nat} (hq : W ≤ q) (hk : 1 ≤ k)
    (repair : Repairs f n q M init W k R) (hx : x ≤ n) (hy : y ≤ n)
    (sx : x % 4 < 2) (sy : y % 4 < 2) (ne : x ≠ y) :
    M.exposes (snapshot f n q M init) R (tag f x) (tag f y) ∨
    M.exposes (snapshot f n q M init) R (tag f y) (tag f x) := by
  let keep := fun z => z = x ∨ z = y
  obtain ⟨sym,win⟩ := repair keep (allowed f n q hq hk keep)
  refine M.lateCover init (schedule f n q keep).live (schedule f n q (fun _ => True)).live q
    (fun h => ne (congrArg Prod.fst h)) ?_ (fun t => sym t _ _) ?_
    (win _ _ ⟨rfl,hx,.inr sx,.inr (.inl rfl)⟩ ⟨rfl,hy,.inr sy,.inr (.inr rfl)⟩)
  · intro i hi
    funext z
    simp [schedule, plan, hi]
  · intro t ht z hz
    rcases hz.2.2.2.resolve_left (by omega) with a | a
    · exact .inl (hz.1.trans (congrArg (tag f) a))
    · exact .inr (hz.1.trans (congrArg (tag f) a))

/-- The code must account for the owner's ID and installed neighbours as well
as private memory. No uniformity of the prepared frame across inputs. -/
abbrev View (S : Type) := Key × S × (Key → Prop)

def view (a : Frame Key State) (x : Key) : View State := (x, a.localState x, a.link x)

def readKey (R : Nat) (c : View State) (i a : Nat) :=
  (i,a) = c.1 ∨ c.2.2 (i,a) ∨ ∃ t < 1+R, M.call (M.silentState c.2.1 t) (i,a)

theorem memory {m W k R : Nat} (pos : 0 < m) (hq : W ≤ q) (hk : 1 ≤ k)
    (codes : List (View State))
    (runs : ∀ g : Nat → Nat, (∀ i < 4*m, g i < 4*m) →
      ∃ a : Frame Key State, a.link = edge g (4*m-1) ∧
      Repairs g (4*m-1) q M a W k R ∧
      (∃ D : Machine.Discipline M (fun z => z = tag g z.1 ∧ z.1 < 4*m),
        ∀ x, x = tag g x.1 ∧ x.1 < 4*m → D.safe (a.localState x)) ∧
      ∀ x < 4*m, x % 4 < 2 → view (snapshot g (4*m-1) q M a) (tag g x) ∈ codes) :
    (4*m) ^ (m+1) ≤ codes.length := by
  let idx := fun i : Nat => i + 2*(i/2)
  let s := (List.range (2*m)).map idx
  have nd : s.Nodup := by
    unfold s List.Nodup
    rw [List.pairwise_map]
    exact List.nodup_range.imp (by intro i j h; unfold idx; omega)
  have good : ∀ x ∈ s, x < 4*m ∧ x % 4 < 2 := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    simp only [idx,List.mem_range] at *
    omega
  refine Count.viewBound (by omega : 0 < 4*m) codes s nd (by simp [s]) pos
    (fun x h => (good x h).1) (readKey M R) ?_
  intro g hg
  obtain ⟨a,links,repair,⟨D,safe⟩,cap⟩ := runs g hg
  refine ⟨fun x => view (snapshot g (4*m-1) q M a) (tag g x),
    fun x h => cap x (good x h).1 (good x h).2, ?_, fun _ _ => .inl rfl, ?_⟩
  · intro x hx i _ b hit
    have ok : (i,b) = tag g i := by
      rcases hit with self | other
      · change (i,b) = (x,g x) at self
        simp only [Prod.mk.injEq] at self
        simp [tag,self.1,self.2]
      · refine (Machine.exposedInput D a safe ?_ (schedule g (4*m-1) q (fun _ => True)).live
          ?_ q R (tag g x) (i,b) ⟨rfl,(good x hx).1⟩ other).1
        · rw [links]
          rintro _ _ ⟨_,j,_,rfl,_,bound,_⟩
          exact ⟨rfl,show j < 4*m by omega⟩
        · intro _ z h
          have bound : z.1 ≤ 4*m-1 := h.2.1
          exact ⟨h.1,by omega⟩
    exact congrArg Prod.snd ok
  · intro x hx y hy ne
    obtain ⟨ax,bx⟩ := good x hx
    obtain ⟨ay,by'⟩ := good y hy
    exact (pairs g (4*m-1) q M a hq hk repair (by omega) (by omega) bx by' ne).imp
      Or.inr Or.inr

end Mesh.S2.Calls.Labels
