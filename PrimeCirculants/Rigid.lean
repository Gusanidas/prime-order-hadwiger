module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The exceptional case. When every half-step pairs up S, the neighbourhoods
in the auxiliary graph are half-sized. Squaring their differences removes
the choice of sign and yields a common quadratic on each part. -/

namespace PrimeCirculants
open Finset
structure Holes {A : Type} [AddCommGroup A] (S : A → Prop) : Prop where
  zero : ¬ S 0
  neg : ∀ {a}, S a → S (-a)
  diff : ∀ {a b}, S a → S b → ¬ S (a - b)

section
variable {A : Type} [AddCommGroup A] {S : A → Prop}

lemma Holes.add (h : Holes S) {a b} (ha : S a) (hb : S b) : ¬ S (a + b) := by
  simpa using h.diff ha (h.neg hb)

lemma Holes.ne (h : Holes S) {a} (ha : S a) : a ≠ 0 :=
  fun e => h.zero (e ▸ ha)
end

variable {p : ℕ} [Fact p.Prime] {S : ZMod p → Prop}

def Rigid (S : ZMod p → Prop) : Prop :=
  ∀ a d, S a → S (2*d) → S (a+d) ∨ S (a-d)

open scoped Classical

noncomputable def points (S : ZMod p → Prop) := univ.filter S
noncomputable def nbr (S : ZMod p → Prop) (a : ZMod p) :=
  (points S).filter fun b => S (2 * (b-a))

@[simp] lemma mem_points {x} : x ∈ points S ↔ S x := by simp [points]
@[simp] lemma mem_nbr {a b} : b ∈ nbr S a ↔ S b ∧ S (2*(b-a)) := by simp [nbr]

lemma reverseStep (h : Holes S) {a b} (e : S (2*(a-b))) : S (2*(b-a)) := by
  rw [← neg_sub a b, mul_neg]
  exact h.neg e

private lemma moment (h : Holes S) (ht : (2 : ZMod p) ≠ 0)
    (r : Rigid S) {a} (ha : S a) :
    (points S).card = 2 * (nbr S a).card ∧
    (∑ d ∈ points S, d^2) = 8 * ∑ b ∈ nbr S a, (b-a)^2 := by
  let N := nbr S a
  let f := fun b : ZMod p => 2 * (b-a)
  have inj : Function.Injective f := by
    intro x y he
    exact sub_left_inj.mp (mul_left_cancel₀ ht he)
  have inj' : Function.Injective (fun b => -f b) := fun _ _ e => inj (neg_inj.mp e)
  have union : points S = N.image f ∪ N.image (fun b => -f b) := by
    ext d
    simp only [mem_points, mem_union, mem_image, N, mem_nbr]
    constructor
    · intro hd
      have e : 2 * (d / 2) = d := mul_div_cancel₀ d ht
      rcases r a (d/2) ha (e.symm ▸ hd : S (2*(d/2))) with l | l
      · left
        exact ⟨_, ⟨l, by simpa [e] using (show S (2*(d/2)) by rw [e]; exact hd)⟩,
          by simp [f, e]⟩
      · right
        refine ⟨_, ⟨l, ?_⟩, ?_⟩
        · rw [show a - d/2 - a = -(d/2) by ring, mul_neg, e]
          exact h.neg hd
        · dsimp [f]
          rw [show a - d/2 - a = -(d/2) by ring, mul_neg, e, neg_neg]
    · rintro (⟨b, ⟨_, hb⟩, rfl⟩ | ⟨b, ⟨_, hb⟩, rfl⟩)
      · exact hb
      · exact h.neg hb
  have disj : Disjoint (N.image f) (N.image fun b => -f b) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc,eq⟩ := mem_image.mp hy
    have he : -(c-a) = b-a := mul_left_cancel₀ ht (by rw [mul_neg]; exact eq)
    have bc : b-c = 2*(b-a) := by linear_combination he
    exact h.diff (mem_nbr.mp hb).1 (mem_nbr.mp hc).1
      (by rw [bc]; exact (mem_nbr.mp hb).2)
  rw [union, card_union_of_disjoint disj, card_image_of_injective _ inj,
    card_image_of_injective _ inj', sum_union disj, sum_image inj.injOn, sum_image inj'.injOn]
  constructor
  · exact (two_mul _).symm
  · rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun x _ => by dsimp [f]; ring

private lemma nbr_eq (h : Holes S) (ht : (2 : ZMod p) ≠ 0)
    (r : Rigid S) {a b} (ha : S a) (hb : b ∈ nbr S a) :
    nbr S b = points S \ nbr S a := by
  have c := (moment h ht r ha).1
  have c' := (moment h ht r (mem_nbr.mp hb).1).1
  have sub : nbr S a ⊆ points S := filter_subset _ _
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨hs,he⟩ := mem_nbr.mp hx
    refine mem_sdiff.mpr ⟨mem_points.mpr hs, fun hx' => ?_⟩
    apply h.diff (mem_nbr.mp hx').2 (mem_nbr.mp hb).2
    rwa [show 2*(x-a) - 2*(b-a) = 2*(x-b) by ring]
  · rw [card_sdiff_of_subset sub]
    omega

private lemma sum_pair {N : Finset (ZMod p)} {a b : ZMod p} (hne : a ≠ b)
    (he : ∑ x ∈ N, (x-a)^2 = ∑ x ∈ N, (x-b)^2) :
    (N.card : ZMod p) * (a+b) = 2 * ∑ x ∈ N, x := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a-b) * ((N.card : ZMod p)*(a+b) - 2*∑ x ∈ N, x) = 0 from
    calc
      _ = ∑ x ∈ N, (a-b) * ((a+b) - 2*x) := by
        rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      _ = ∑ x ∈ N, ((x-a)^2 - (x-b)^2) := sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [sum_sub_distrib, he, sub_self])).resolve_left
  exact sub_ne_zero.mpr hne

theorem rigid_bound (h : Holes S) (ht : (2 : ZMod p) ≠ 0)
    (r : Rigid S) (ha : S 2) : (points S).card ≤ 4 := by
  have c := (moment h ht r ha).1
  by_contra! large
  obtain ⟨a, ha', b, hb', e, he', hab, hae, hbe⟩ :=
    two_lt_card.mp (show 2 < (nbr S 2).card by omega)
  let N := points S \ nbr S 2
  have eqn (x : ZMod p) (hx : x ∈ nbr S 2) :
      (∑ d ∈ points S, d^2) = 8 * ∑ y ∈ N, (y-x)^2 := by
    rw [← show nbr S x = N from nbr_eq h ht r ha hx]
    exact (moment h ht r (mem_nbr.mp hx).1).2
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2*2*2 by ring]
    exact mul_ne_zero (mul_ne_zero ht ht) ht
  have ab := sum_pair hab (mul_left_cancel₀ h8 ((eqn a ha').symm.trans (eqn b hb')))
  have ae := sum_pair hae (mul_left_cancel₀ h8 ((eqn a ha').symm.trans (eqn e he')))
  have nz : (N.card : ZMod p) ≠ 0 := by
    have up : (points S).card < p := by
      simpa only [ZMod.card] using card_lt_univ_of_notMem (show (0 : ZMod p) ∉ points S by simp [h.zero])
    have nc : (points S).card = 2*N.card := by
      rw [← show nbr S a = N from nbr_eq h ht r ha ha']
      exact (moment h ht r (mem_nbr.mp ha').1).1
    exact fun hz => by
      have := Nat.le_of_dvd (show 0 < N.card by omega)
        ((ZMod.natCast_eq_zero_iff _ _).mp hz)
      omega
  exact hbe (add_left_cancel (mul_left_cancel₀ nz (ab.trans ae.symm)))

end PrimeCirculants
