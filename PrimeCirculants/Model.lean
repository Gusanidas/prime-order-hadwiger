module

public import PrimeCirculants.Packing

@[expose] public section

/-! Convert a simultaneous switch plan into a family of touching edges with a
common adjacent singleton. All differences are still in walk coordinates. -/
namespace PrimeCirculants
variable {p : ℕ} [Fact p.Prime] {S : ZMod p → Prop}

def Meets (S : ZMod p → Prop) (x y a b : ZMod p) :=
  ∃ u v, Hit x y u ∧ Hit a b v ∧ ¬ S (v-u)

private lemma contact (h : Holes S) {x y : ZMod p} (e : Allowed S (y-x)) (a : ZMod p) :
    Meets S x y a (a+1) := by
  by_contra no
  have all (u v) (hu : Hit x y u) (hv : Hit a (a+1) v) : S (v-u) :=
    by_contra fun n => no ⟨u,v,hu,hv,n⟩
  rcases e.2 with step | step
  · apply h.diff (all x a (.inl rfl) (.inl rfl)) (all y (a+1) (.inr rfl) (.inr rfl))
    convert step using 1; ring
  · apply h.diff (all x (a+1) (.inl rfl) (.inr rfl)) (all y a (.inr rfl) (.inl rfl))
    convert step using 1; ring

private lemma Meets.flip (h : Holes S) {x y a b} (m : Meets S x y a b) : Meets S a b x y := by
  obtain ⟨u,v,hu,hv,hn⟩ := m
  exact ⟨v,u,hv,hu, fun e => hn (by simpa using h.neg e)⟩

structure Pairs (S : ZMod p → Prop) where
  x : Fin (p/2) → ZMod p
  y : Fin (p/2) → ZMod p
  nz : ∀ i z, Hit (x i) (y i) z → z ≠ 0
  edge : ∀ i, x i ≠ y i ∧ ¬ S (y i-x i)
  single : ∀ i, ∃ z, Hit (x i) (y i) z ∧ ¬ S z
  separate : ∀ i j z, Hit (x i) (y i) z → Hit (x j) (y j) z → i = j
  meets : ∀ i j, Meets S (x i) (y i) (x j) (y j)

private lemma unit_ok (h : Holes S) (two : S 2) (i : ZMod p) :
    Allowed S (i+1-i) := by
  rw [show i+1-i = 1 by ring]
  exact ⟨not_one h two, Or.inr (by rwa [one_add_one_eq_two])⟩

namespace Plan
variable (P : Plan S)

lemma assigned_ok (h : Holes S) (odd : p%2 = 1) (two : S 2)
    {i x y} (s : Start i) (a : P.Assigned i x y) :
    x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ Allowed S (y-x) ∧ (¬ S x ∨ ¬ S y) := by
  rcases a with ⟨f,xi,yi⟩ | c
  · subst x y
    refine ⟨s.nz, s.nz_next odd, by simp, unit_ok h two i, ?_⟩
    by_cases hi : S i
    · exact Or.inr fun hj => f.1 ⟨s,hi,hj⟩
    · exact Or.inl hi
  · obtain ⟨hx,hy,nx,ny,ok⟩ := P.changed_facts odd c
    exact ⟨nx,ny,fun eq => hy (eq ▸ hx),ok,Or.inr hy⟩

theorem pack (h : Holes S) (odd : p%2 = 1) (two : S 2) (P : Plan S) :
    Nonempty (Pairs S) := by
  let f := fun i : Fin (p/2) => ((2*i.val+1 : ℕ) : ZMod p)
  have val (i : Fin (p/2)) : (f i).val = 2*i.val+1 :=
    ZMod.val_natCast_of_lt (by omega)
  have start (i) : Start (f i) := by unfold Start; rw [val]; omega
  have inj : Function.Injective f := by
    intro i j e
    have eq := congrArg ZMod.val e
    rw [val, val] at eq
    exact Fin.ext (by omega)
  choose x y a using fun i => P.exists_pair (f i)
  have ok i := P.assigned_ok h odd two (start i) (a i)
  refine ⟨⟨x,y,?_,?_,?_,?_,?_⟩⟩
  · intro i z hz
    rcases hz with rfl | rfl
    · exact (ok i).1
    · exact (ok i).2.1
  · exact fun i => ⟨(ok i).2.2.1,(ok i).2.2.2.1.1⟩
  · intro i
    rcases (ok i).2.2.2.2 with l|r
    · exact ⟨_,Or.inl rfl,l⟩
    · exact ⟨_,Or.inr rfl,r⟩
  · intro i j z hi hj
    apply inj
    rcases a i with ⟨fi,xi,yi⟩ | ci <;> rcases a j with ⟨fj,xj,yj⟩ | cj
    · rw [xi,yi] at hi
      rw [xj,yj] at hj
      exact old_unique odd (start i) (start j) hi hj
    · rw [xi,yi] at hi
      exact (P.fresh_sep odd (start i) fi cj hi hj).elim
    · rw [xj,yj] at hj
      exact (P.fresh_sep odd (start j) fj ci hj hi).elim
    · exact P.changed_sep h odd two ci cj hi hj
  · intro i j
    rcases a j with ⟨_,xj,yj⟩ | cj
    · rw [xj,yj]
      exact contact h (ok i).2.2.2.1 _
    rcases a i with ⟨_,xi,yi⟩ | ci
    · rw [xi,yi]
      exact Meets.flip h (contact h (ok j).2.2.2.1 _)
    · exact ⟨_,_,Or.inl rfl,Or.inl rfl,
        h.diff (P.changed_facts odd cj).1 (P.changed_facts odd ci).1⟩

end Plan

theorem normalized_model (h : Holes S) (odd : p%2 = 1) (ht : (2 : ZMod p) ≠ 0)
    (ne : ∃ x, S x) : ∃ d, d ≠ 0 ∧ Nonempty (Pairs (Scaled S d)) := by
  obtain ⟨d,nd,two,cases⟩ := choose_step h ht ne
  obtain ⟨P⟩ := makePlan (h.scale d) odd two cases
  exact ⟨d,nd,Plan.pack (h.scale d) odd two P⟩

end PrimeCirculants
