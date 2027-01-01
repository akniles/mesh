import MeshProtocol.ChannelBlock

namespace Mesh.Channel.Flood
variable {I : Type}
abbrev Memory (I : Type) := List (Desc I Unit)
def learn (m : Memory I) (self : Desc I Unit) (es : List (Notice I Unit)) :=
  self :: (m ++ es.flatMap Notice.refs)
def share (l : Memory I) : Notice I Unit → List (Act I Unit)
  | .external p => [.send p.1 true ⟨l,[]⟩]
  | .ordinary p => [.send p.1 false ⟨l,[]⟩]
  | .receive _ _ _ => []

theorem output (l : Memory I) (es : List (Notice I Unit)) (p : Desc I Unit)
    (a : Act I Unit) (ha : a ∈ l.map Act.call ++ es.flatMap (share l)) (h : p ∈ a.refs) : p ∈ l := by
  rcases List.mem_append.mp ha with c|s
  · obtain ⟨q,g,rfl⟩ := List.mem_map.mp c
    cases List.mem_singleton.mp h; exact g
  obtain ⟨e,_,g⟩ := List.mem_flatMap.mp s
  cases e <;> simp [share] at g <;> subst a <;> exact h

def agent : Machine I Unit (Memory I) where
  init _ _ := []
  held := id
  accepts _ _ := True
  step m self es _ :=
    let l := learn m self es
    (l,l.map Act.call ++ es.flatMap (share l))
  empty _ _ := rfl
  localRefs := by
    intro m self es _ p h
    have g : p ∈ learn m self es := by
      rcases h with a|⟨a,b,c⟩
      · exact a
      · exact output _ _ _ a b c
    simp only [learn,List.mem_cons,List.mem_append,List.mem_flatMap] at g
    exact g.elim (fun a => .inr (.inl a)) (fun b => b.imp_right Or.inr)

variable {Δ T : Nat} (F : Run (agent (I:=I)) Δ T)
theorem active {t : Nat} {u : I} (onl : F.online t u) :
    F.mem (t+1) u = learn (F.mem t u) (u,()) (F.obs t u) ∧
    F.acts t u = (F.mem (t+1) u).map Act.call ++ (F.obs t u).flatMap (share (F.mem (t+1) u)) := by
  have g := F.runs t u onl
  have a : F.mem (t+1) u = learn (F.mem t u) (u,()) (F.obs t u) := congrArg Prod.fst g
  exact ⟨a,by rw [a]; exact congrArg Prod.snd g⟩

theorem noClose (t : Nat) (u v : I) : .close v ∉ F.acts t u := by
  by_cases onl : F.online t u
  · rw [(active F onl).2]
    intro h
    rcases List.mem_append.mp h with a|a
    · simp at a
    obtain ⟨e,_,g⟩ := List.mem_flatMap.mp a
    cases e <;> simp [share] at g
  · rw [(F.sleeps _ _ onl).2.1]; simp

theorem ready {s : Nat} {u v : I} (known : (v,()) ∈ F.mem (s+1) u)
    (dir : F.toTrace.Direction s (s+Δ) u v) :
    ∃ i d, (F.acts s u)[i]? = some (.call (v,())) ∧ F.finish u s i = some d ∧ s < d ∧ d ≤ s+Δ := by
  have onl := (F.directs _ _ _ (dir s (Nat.le_refl _) (by omega))).2.1
  have c : .call (v,()) ∈ F.acts s u := by
    rw [(active F onl).2]; exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,known,rfl⟩))
  obtain ⟨i,a⟩ := List.mem_iff_getElem?.mp c
  obtain ⟨d,h⟩ := F.opens _ _ _ _ _ a rfl dir (fun _ _ _ => trivial)
  obtain ⟨_,_,_,g,b,_⟩ := F.sound _ _ _ _ h
  exact ⟨i,d,a,h,g.1,b⟩

theorem one {s : Nat} {u v : I} (unit : Δ = 1) (ch : F.toTrace.ChannelAt T s u v)
    (dir : F.toTrace.Direction s (s+1) u v) :
    (∃ i, (F.acts s u)[i]? = some (.call (v,())) ∧ F.finish u s i = some (s+1)) ∧
    F.linked (s+1) u v := by
  subst Δ
  have onl := (F.channels _ _ _ ch).2.1
  have known : (v,()) ∈ F.mem (s+1) u := by
    rw [(active F onl).1]
    exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,(F.external _ _ _ _).mpr ⟨ch,rfl⟩,List.mem_singleton_self _⟩))))
  obtain ⟨i,d,a,h,l,b⟩ := ready F known dir
  have eq : d = s+1 := by omega
  subst d
  have z := (F.directs _ _ _ (dir (s+1) (by omega) (Nat.le_refl _))).2
  refine ⟨⟨i,a,h⟩,?_⟩
  exact (F.next _ _ _).mpr ⟨z.1,z.2,noClose F _ _ _,noClose F _ _ _,.inr ⟨s,i,(),.inl ⟨a,h⟩⟩⟩

open Sync
noncomputable section
variable (ω : Tape Bool) (m : Nat)
local notation "X" => Sync.run (Block.plan (m+2)) agent ω

theorem genuine : (X).linked (m+1) false true ∧ (X).broken (m+2) false true ∧
    (∃ i, ((X).acts (m+1) false)[i]? = some (.call (true,())) ∧
      (X).finish false (m+1) i = some (m+2)) ∧ (X).linked (m+2) false true := by
  have ch (s : Nat) (b : s ≤ m+2) : (X).toTrace.ChannelAt (m+2) s false true :=
    ⟨0,Nat.zero_le _,by omega,.inl ⟨rfl,rfl,rfl⟩⟩
  have r (s : Nat) (b : s ≤ m+2) := one (X) rfl (ch s b) (fun _ _ _ => Bool.false_ne_true)
  exact ⟨(r m (by omega)).2,
    ⟨rfl,Bool.false_ne_true⟩,(r (m+1) (by omega)).1,(r (m+1) (by omega)).2⟩
end
end Mesh.Channel.Flood
