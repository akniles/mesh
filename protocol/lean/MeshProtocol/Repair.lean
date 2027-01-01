import MeshProtocol.Flood

namespace Mesh.Flood
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {Δ : Nat} (E : Execution (proto Id) Δ)

theorem flipLink {t : Nat} {x y : Id} (h : E.linked t x y) : E.linked t y x := by
  induction t with
  | zero => exact (E.no_links _ _ h).elim
  | succ t ih =>
    obtain ⟨a,b,c,d⟩ := (E.link_next _ _ _).mp h
    exact (E.link_next _ _ _).mpr ⟨E.allowed_symm a,b.imp ih (fun o => E.opened_symm o),d,c⟩

theorem linkOnline {t : Nat} {x y : Id} (h : E.linked t x y) : E.online t x := by
  cases t with
  | zero => exact (E.no_links _ _ h).elim
  | succ t => exact (E.allowed_online ((E.link_next _ _ _).mp h).1).1

theorem storedLater {s t : Nat} {u x : Id} (h : x ∈ E.memory (s+1) u) (le : s ≤ t) :
    x ∈ E.memory (t+1) u := by
  induction le with
  | refl => exact h
  | step _ ih => exact retain E ih

theorem relay {s : Nat} {u v x : Id} (m : x ∈ E.memory (s+1) u)
    (edge : ∀ t, s ≤ t → t ≤ s+Δ → E.linked t u v) : x ∈ E.memory (s+Δ+1) v := by
  have l := edge s le_rfl (by omega)
  have send := (acts E s u (.send v x)).mpr
    ⟨linkOnline E l,v,(linkedStored E (flipLink E l)).2,.inr ⟨x,m,rfl⟩⟩
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp send
  obtain ⟨t,j,a,b,arr⟩ := E.sent_received hi edge
  have on := linkOnline E (flipLink E (edge t a.le b))
  have ev := (E.received_sent t j u v x).mpr ⟨s,i,a,b,l,on,hi,arr⟩
  refine storedLater E (s := t) ?_ b
  have f := congrArg Prod.fst (E.runs on)
  dsimp only [proto] at f
  rw [f]
  exact List.mem_dedup.mpr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨_,List.mem_iff_getElem?.mpr ⟨j,ev⟩,by simp [learn]⟩)))

theorem dialStored {s d : Nat} {u x : Id} (m : x ∈ E.memory (s+1) u)
    (time : s+Δ ≤ d) (a : ∀ t, s ≤ t → t ≤ d → E.allowed t u x) : E.linked d u x := by
  have on := (E.allowed_online (a s le_rfl (by omega))).1
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ((acts E s u (.link x)).mpr ⟨on,x,m,.inl rfl⟩)
  obtain ⟨q,lo,up,fin⟩ := E.asked_opens hi (fun t l b => ⟨a t l (by omega),trivial⟩)
  have op := (E.opened_iff q u x).mpr ⟨s,i,lo,up,.inl ⟨hi,fin,trivial⟩⟩
  suffices ∀ t, q ≤ t → t ≤ d → E.linked t u x from this _ (by omega) le_rfl
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro l b
    refine (E.link_next _ _ _).mpr ⟨a _ (by omega) b,?_,by simp [acts]⟩
    by_cases eq : q = t+1
    · exact .inr (eq ▸ op)
    exact .inl (ih (by omega) (by omega))

/-- The first edge may already have disappeared when the remaining relays occur. -/
theorem shortcut {s d n : Nat} {x u v : Id} (first : E.linked s x u)
    (route : Within (fun y z => ∀ t, s ≤ t → t ≤ s+n*Δ → E.linked t y z) n u v)
    (time : s+n*Δ+Δ ≤ d) (a : ∀ t, s+n*Δ ≤ t → t ≤ d → E.allowed t x v) :
    E.linked d x v := by
  suffices ∀ j w, Within (fun y z => ∀ t, s ≤ t → t ≤ s+n*Δ → E.linked t y z) j u w →
      j ≤ n → x ∈ E.memory (s+j*Δ+1) w from
    flipLink E (dialStored E (this n v route le_rfl) time (fun t l b => E.allowed_symm (a t l b)))
  clear route
  intro j w p
  induction p with
  | here => intro; exact storedLater E (linkedStored E first).2 (by omega)
  | @next j _ y z _ edge ih =>
    intro le
    have bound := Nat.mul_le_mul_right Δ le
    rw [Nat.succ_mul] at bound ⊢
    rw [← Nat.add_assoc s]
    exact relay E (ih first (by omega)) (fun t l b => edge t (by omega) (by omega))

def Internal (T t : Nat) (x y : Id) := E.Bonded T t x y ∧ E.linked t x y

theorem carrySmall {T t n₀ : Nat} {u v : Id} (g : E.SmallNetworksGrow T n₀)
    (small : ∃ n < n₀, AtMost n (E.network T t u)) (on : E.online t u)
    (p : Path (Internal E T t) u v) : Path (Internal E T (t+1)) u v := by
  induction p with
  | here => exact .here _
  | @next y z p edge ih =>
    have xy : E.Bonded T t u y := Path.keeps (P := E.Bonded T t u) (Step := Internal E T t)
      (fun e b => b.trans e.1) p (.self on)
    by_cases eq : y = z
    · subst z; exact ih
    have next := ih
    obtain ⟨n,l,h⟩ := small
    have a := g _ _ _ edge.1 eq ⟨n,l,fun L nd all => h L nd
      (fun w hw => (xy.trans edge.1).trans (all w hw))⟩
    exact next.next ⟨edge.1.keep (E.allowed_online a).1 (E.allowed_online (E.allowed_symm a)).1,
      (E.link_next _ _ _).mpr ⟨a,.inl edge.2,by simp [acts]⟩⟩

/-- Outstanding proof obligation, not a clause of Admissible. Only cuts separating
surviving members of a large predecessor need a witness. Routes may leave the class. -/
def RepairCuts (T n₀ H : Nat) := ∀ t u v, t+1 < H → E.Bonded T t u v →
  E.online (t+1) u → E.online (t+1) v → (¬ ∃ n < n₀, AtMost n (E.network T t u)) →
  ∀ C : Id → Prop, C u → ¬ C v → ∃ x y, E.Bonded T (t+1) u x ∧ E.Bonded T (t+1) u y ∧
    C x ∧ ¬ C y ∧ (E.linked t x y ∧ E.allowed (t+1) x y ∨
      ∃ s n z, E.linked s x z ∧
        Within (fun a b => ∀ r, s ≤ r → r ≤ s+n*Δ → E.linked r a b) n z y ∧
        s+n*Δ+Δ ≤ t+1 ∧ ∀ r, s+n*Δ ≤ r → r ≤ t+1 → E.allowed r x y)

theorem keepsOfRepair {T k n₀ a f pct H : Nat} {W : Nat → Nat}
    (adm : E.Admissible k T n₀ a f pct W) (pos : 0 < T) (delay : Δ ≤ T)
    (cuts : RepairCuts E T n₀ H) : E.KeepsBonds T H := by
  obtain ⟨few,_,_,_,grow,_,stable,_⟩ := adm
  intro t u v lt b
  suffices Path (Internal E T t) u v by
    clear b lt
    induction this with
    | here => exact .here _
    | next _ e ih => exact ih.next e.2
  induction b with
  | self _ => exact .here _
  | contact c h => exact .single ⟨.contact c h,(mergeReserve E few pos stable delay).2 _ _ _ c⟩
  | back l rs off out h => exact .single ⟨.back l rs off out h, backDeadline E l rs h delay⟩
  | symm _ ih => exact Path.symm (fun e => ⟨e.1.symm,flipLink E e.2⟩) (ih lt)
  | trans _ _ i j => exact (i lt).trans (j lt)
  | @keep t u v b onU onV ih =>
    by_cases sm : ∃ n < n₀, AtMost n (E.network T t u)
    · exact carrySmall E grow sm b.onlineLeft (ih (by omega))
    by_contra no
    obtain ⟨x,y,bx,by',px,ny,h⟩ := cuts t u v lt b onU onV sm
      (Path (Internal E T (t+1)) u) (.here _) no
    apply ny
    refine px.next ⟨bx.symm.trans by',?_⟩
    rcases h with ⟨l,a⟩ | ⟨s,n,z,l,p,time,av⟩
    · exact (E.link_next _ _ _).mpr ⟨a,.inl l,by simp [acts]⟩
    exact shortcut E l p time av

end Mesh.Flood
