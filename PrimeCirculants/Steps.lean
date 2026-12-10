module

public import PrimeCirculants.Rigid

@[expose] public section

namespace PrimeCirculants
open Finset
variable {p : ℕ} [Fact p.Prime] {S : ZMod p → Prop}

/-- First endpoint of a pair in the normalized walk. -/
def Start (i : ZMod p) := i.val % 2 = 1
def Bad (S : ZMod p → Prop) (i : ZMod p) := Start i ∧ S i ∧ S (i+1)

lemma val_inc {x : ZMod p} (hx : x.val + 1 < p) : (x+1).val = x.val+1 := by
  simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] using
    (ZMod.val_natCast_of_lt hx)

lemma at_end {x : ZMod p} (hx : x.val + 1 = p) : x = -1 := by
  apply eq_neg_of_add_eq_zero_left
  simpa using congrArg (fun n : ℕ => (n : ZMod p)) hx

lemma Start.up {x : ZMod p} (s : Start x) (odd : p % 2 = 1) : x.val + 1 < p := by
  unfold Start at s
  have := x.val_lt
  omega

lemma Start.nz {x : ZMod p} (s : Start x) : x ≠ 0 := by
  rintro rfl
  simp [Start] at s

lemma Start.not_next {x : ZMod p} (s : Start x) (odd : p % 2 = 1) : ¬ Start (x+1) := by
  have := val_inc (s.up odd)
  unfold Start at *
  omega

lemma Start.nz_next {x : ZMod p} (s : Start x) (odd : p % 2 = 1) : x+1 ≠ 0 := by
  intro hz
  have := val_inc (s.up odd)
  simp [hz] at this

lemma not_one (h : Holes S) (two : S 2) : ¬ S 1 := by
  intro h1
  exact h.add h1 h1 (by rwa [one_add_one_eq_two])

lemma rigid_clean (h : Holes S) (odd : p % 2 = 1) (two : S 2) (three : S 3)
    (r : Rigid S) (i : ZMod p) (bad : Bad S i) : False := by
  have le := rigid_bound h (h.ne two) r two
  obtain ⟨si, hi, hj⟩ := bad
  have hp := (Fact.out : p.Prime).two_le
  have p3 : 3 < p := by
    by_contra! h3
    have he : p = 3 := by omega
    exact h.ne three (by simpa [he] using ZMod.natCast_self p)
  have v2 : (2 : ZMod p).val = 2 := by
    simpa using ZMod.val_natCast_of_lt (show 2 < p by omega)
  have v3 : (3 : ZMod p).val = 3 := by simpa using ZMod.val_natCast_of_lt p3
  have u := si.up odd
  have not3 : i ≠ 3 := by
    rintro rfl
    exact h.diff hj two (by convert two using 1; ring)
  have ni : i.val ≠ 3 := fun e => not3 (ZMod.val_injective p (e.trans v3.symm))
  have not1 : i.val ≠ 1 := by
    intro e
    exact not_one h two (by have eq := i.natCast_zmod_val; rw [e, Nat.cast_one] at eq; rwa [eq])
  unfold Start at si
  have hp5 : 5 < p := by omega
  have : NeZero (2 : ZMod p) := ⟨h.ne two⟩
  have : NeZero (3 : ZMod p) := ⟨h.ne three⟩
  have vn2 := ZMod.val_neg_of_ne_zero (2 : ZMod p)
  have vn3 := ZMod.val_neg_of_ne_zero (3 : ZMod p)
  have notm2 : i ≠ -2 := by
    rintro rfl
    exact not_one h two (by convert h.neg hj using 1; ring)
  have nm : i.val ≠ p-2 := fun e => notm2 (ZMod.val_injective p (by omega))
  have sub : ({i,2,3,-2,-3} : Finset (ZMod p)) ⊆ points S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [hi, two, three, h.neg two, h.neg three]
  have c := card_le_card sub
  have neq {x y : ZMod p} (v : x.val ≠ y.val) : x ≠ y := fun e => v (congrArg ZMod.val e)
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
    card_insert_of_notMem, card_singleton] at c
  · omega
  all_goals simp only [mem_insert, mem_singleton, not_or]
  all_goals repeat' first | constructor | apply neq; omega

def Scaled (S : ZMod p → Prop) (d x : ZMod p) := S (x*d)

lemma Holes.scale (h : Holes S) (d : ZMod p) : Holes (Scaled S d) where
  zero := by simpa [Scaled] using h.zero
  neg := by intro x hx; simpa [Scaled] using h.neg hx
  diff := by intro x y hx hy; simpa [Scaled, sub_mul] using h.diff hx hy

/-- Choose the step before doing any switches. -/
theorem choose_step (h : Holes S) (ht : (2 : ZMod p) ≠ 0) (ne : ∃ x, S x) :
    ∃ d : ZMod p, d ≠ 0 ∧ Scaled S d 2 ∧
      (¬ Scaled S d 3 ∨ Rigid (Scaled S d) ∨
       ∃ t, Scaled S d t ∧ ¬ Scaled S d (t-1) ∧ ¬ Scaled S d (t+1)) := by
  by_cases h3 : ∃ d, S (2*d) ∧ ¬ S (3*d)
  · obtain ⟨d,hd,h3⟩ := h3
    exact ⟨d, right_ne_zero_of_mul (h.ne hd), hd, Or.inl h3⟩
  by_cases hr : Rigid S
  · obtain ⟨x,hx⟩ := ne
    let d := x/2
    have hd : S (2*d) := by rwa [show 2*d = x from mul_div_cancel₀ x ht]
    refine ⟨d, right_ne_zero_of_mul (h.ne hd), hd, Or.inr (Or.inl ?_)⟩
    intro a u ha hu
    simpa only [Scaled, add_mul, sub_mul] using
      hr (a*d) (u*d) ha (by simpa only [Scaled, mul_assoc] using hu)
  unfold Rigid at hr
  push Not at hr
  obtain ⟨a,d,ha,hd,plus,minus⟩ := hr
  have dn := right_ne_zero_of_mul (h.ne hd)
  refine ⟨d, dn, hd, Or.inr (Or.inr ⟨a/d, ?_, ?_, ?_⟩)⟩
  all_goals simp [Scaled, add_mul, sub_mul, div_mul_cancel₀ _ dn, ha, plus, minus]

end PrimeCirculants
