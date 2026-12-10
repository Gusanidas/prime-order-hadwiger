module

public import PrimeCirculants.Switch

@[expose] public section

/-! Splice the switches simultaneously, retaining the original index of
each branch. A changed branch is indexed by the defect or its donor. -/
namespace PrimeCirculants
variable {p : ℕ} [Fact p.Prime] {S : ZMod p → Prop}

def Hit (x y z : ZMod p) := z = x ∨ z = y

lemma old_unique (odd : p%2 = 1) {a b x : ZMod p}
    (sa : Start a) (sb : Start b) (ha : Hit a (a+1) x) (hb : Hit b (b+1) x) : a = b := by
  have := sa.not_next odd
  have := sb.not_next odd
  unfold Hit at *
  grind

structure Plan (S : ZMod p → Prop) where
  t : ZMod p
  j : {i // Bad S i} → ZMod p
  u : {i // Bad S i} → ZMod p
  v : {i // Bad S i} → ZMod p
  win : ∀ a, Window t a.val (j a)
  ok : ∀ a, Donor S a.val (j a) (u a) (v a)

lemma makePlan (h : Holes S) (odd : p%2 = 1) (two : S 2)
    (cases : ¬ S 3 ∨ Rigid S ∨ ∃ t, S t ∧ ¬ S (t-1) ∧ ¬ S (t+1)) :
    Nonempty (Plan S) := by
  obtain ⟨t,f⟩ := donors h odd two cases
  have g := fun a : {i // Bad S i} => f a.val a.property
  choose j u v hj using g
  exact ⟨⟨t,j,u,v,fun a => (hj a).1,fun a => (hj a).2⟩⟩

namespace Plan
variable (P : Plan S)

def Fresh (i : ZMod p) := ¬ Bad S i ∧ ∀ a, P.j a ≠ i

def Changed (i x y : ZMod p) :=
  ∃ a, (i = a.val ∧ x = a.val ∧ y = P.u a) ∨
    (i = P.j a ∧ x = a.val+1 ∧ y = P.v a)

def Assigned (i x y : ZMod p) := (P.Fresh i ∧ x = i ∧ y = i+1) ∨ P.Changed i x y

lemma exists_pair (i : ZMod p) : ∃ x y, P.Assigned i x y := by
  by_cases b : Bad S i
  · exact ⟨_,_,Or.inr ⟨⟨i,b⟩, Or.inl ⟨rfl,rfl,rfl⟩⟩⟩
  by_cases j : ∃ a, P.j a = i
  · obtain ⟨a,rfl⟩ := j
    exact ⟨_,_,Or.inr ⟨a, Or.inr ⟨rfl,rfl,rfl⟩⟩⟩
  · exact ⟨_,_,Or.inl ⟨⟨b, fun a e => j ⟨a,e⟩⟩,rfl,rfl⟩⟩

lemma changed_facts (odd : p%2 = 1) {i x y} (e : P.Changed i x y) :
    S x ∧ ¬ S y ∧ x ≠ 0 ∧ y ≠ 0 ∧ Allowed S (y-x) := by
  obtain ⟨a,ha⟩ := e
  have d := P.ok a
  have b := a.property
  have nz := d.start.nz
  have nz' := d.start.nz_next odd
  have not1 := d.out₁
  have not2 := d.out₂
  have ord := d.order
  rcases ha with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨b.2.1, by grind, b.1.nz, by grind, d.edge₁⟩
  · exact ⟨b.2.2, by grind, b.1.nz_next odd, by grind, d.edge₂⟩

lemma fresh_sep (odd : p%2 = 1) {i k x y z} (s : Start i) (f : P.Fresh i)
    (e : P.Changed k x y) (hi : Hit i (i+1) z) (hk : Hit x y z) : False := by
  obtain ⟨a,ha⟩ := e
  have b := a.property
  have d := P.ok a
  have h₁ : ¬ Hit a.val (a.val+1) z := by
    intro hz
    have eq := old_unique odd b.1 s hz hi
    exact f.1 (eq ▸ b)
  have h₂ : ¬ Hit (P.j a) (P.j a+1) z :=
    fun hz => f.2 a (old_unique odd d.start s hz hi)
  have := d.order
  unfold Hit at *
  grind

lemma changed_sep (h : Holes S) (odd : p%2 = 1) (two : S 2)
    {i k x y w v z} (e : P.Changed i x y) (f : P.Changed k w v)
    (l : Hit x y z) (m : Hit w v z) : i = k := by
  have sx := (P.changed_facts odd e).1
  have sy := (P.changed_facts odd e).2.1
  have sw := (P.changed_facts odd f).1
  have sv := (P.changed_facts odd f).2.1
  have same : x = w ∨ y = v := by unfold Hit at *; grind
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := f
  have da := (P.ok a).order
  have db := (P.ok b).order
  have eq : a = b := by
    apply Subtype.ext
    rcases same with eq | eq
    · apply old_unique odd a.property.1 b.property.1 (x := x) <;> unfold Hit <;> grind
    · have je : P.j a = P.j b := by
        apply old_unique odd (P.ok a).start (P.ok b).start (x := y) <;> unfold Hit <;> grind
      exact window_inj h odd two a.property b.property (P.win a) (je.symm ▸ P.win b)
  subst b
  have ne : P.u a ≠ P.v a := by grind
  have ne' : a.val ≠ a.val+1 := by simp
  unfold Hit at *
  grind

end Plan
end PrimeCirculants
