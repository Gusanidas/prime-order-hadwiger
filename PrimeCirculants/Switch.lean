module

public import PrimeCirculants.Steps

@[expose] public section

namespace PrimeCirculants
variable {p : ℕ} [Fact p.Prime] {S : ZMod p → Prop}

def Allowed (S : ZMod p → Prop) (e : ZMod p) :=
  ¬ S e ∧ (S (e-1) ∨ S (e+1))

def Window (t i j : ZMod p) := j = i+t ∨ j = i+t-1 ∨ j = i+t+1

/-- u and v are the donor endpoints in the order in which they are used. -/
structure Donor (S : ZMod p → Prop) (i j u v : ZMod p) : Prop where
  start : Start j
  order : (u = j ∧ v = j+1) ∨ (u = j+1 ∧ v = j)
  out₁ : ¬ S j
  out₂ : ¬ S (j+1)
  edge₁ : Allowed S (u-i)
  edge₂ : Allowed S (v-(i+1))

lemma window_inj (h : Holes S) (odd : p%2 = 1) (two : S 2)
    {i k j t : ZMod p} (bi : Bad S i) (bk : Bad S k)
    (wi : Window t i j) (wk : Window t k j) : i = k := by
  have e₁ : i ≠ k+1 := fun eq => bk.1.not_next odd (eq ▸ bi.1)
  have e₂ : k ≠ i+1 := fun eq => bi.1.not_next odd (eq ▸ bk.1)
  have e₃ : i-k ≠ 2 := fun eq => h.diff bi.2.1 bk.2.1 (eq.symm ▸ two)
  have e₄ : k-i ≠ 2 := fun eq => h.diff bk.2.1 bi.2.1 (eq.symm ▸ two)
  unfold Window at wi wk
  grind

private lemma aligned {t i : ZMod p} (st : S t) (minus : ¬ S (t-1)) (plus : ¬ S (t+1))
    (s : Start (i+t)) (o : ¬ S (i+t)) (o' : ¬ S (i+t+1)) :
    Donor S i (i+t) (i+t+1) (i+t) := by
  refine ⟨s, Or.inr ⟨rfl,rfl⟩, o, o', ?_, ?_⟩
  · rw [show i+t+1-i = t+1 by ring]
    exact ⟨plus, Or.inl (by simpa using st)⟩
  · rw [show i+t-(i+1) = t-1 by ring]
    exact ⟨minus, Or.inr (by simpa using st)⟩

private lemma parallel {i j : ZMod p} (s : Start j) (o : ¬ S j) (o' : ¬ S (j+1))
    (e : Allowed S (j-i)) : Donor S i j j (j+1) :=
  ⟨s, Or.inl ⟨rfl,rfl⟩, o, o', e, by simpa using e⟩

private lemma adjacent (h : Holes S) (odd : p%2 = 1) (two : S 2) (three : ¬ S 3)
    {i} (b : Bad S i) : Donor S i (i+2) (i+2+1) (i+2) := by
  obtain ⟨s,hi,hj⟩ := b
  have a := val_inc (s.up odd)
  have up : (i+1).val + 1 < p := by
    have := (i+1).val_lt
    by_contra! le
    have e := at_end (show (i+1).val + 1 = p by omega)
    exact not_one h two (by simpa [e] using h.neg hj)
  have v := val_inc up
  rw [add_assoc, one_add_one_eq_two] at v
  apply aligned two (by convert not_one h two using 2; ring) (by convert three using 2; ring)
  · unfold Start at *
    omega
  · exact h.add hi two
  · rw [show i+2+1 = i+1+2 by ring]
    exact h.add hj two

private lemma translated (h : Holes S) (three : S 3)
    {t i} (st : S t) (minus : ¬ S (t-1)) (plus : ¬ S (t+1))
    (b : Bad S i) : ∃ j u v, Window t i j ∧ Donor S i j u v := by
  obtain ⟨_,hi,hj⟩ := b
  have o := h.add hi st
  have o' : ¬ S (i+t+1) := by rw [show i+t+1 = i+1+t by ring]; exact h.add hj st
  by_cases a : Start (i+t)
  · exact ⟨_,_,_, Or.inl rfl, aligned st minus plus a o o'⟩
  have nz : i+t ≠ 0 := by
    intro e
    apply minus
    rw [show t-1 = -(i+1) by linear_combination e]
    exact h.neg hj
  have nz' : i+t+1 ≠ 0 := by
    intro e
    apply plus
    rw [show t+1 = -i by linear_combination e]
    exact h.neg hi
  have lo : 0 < (i+t).val := by
    by_contra! hv
    apply nz
    exact ZMod.val_injective p (by simp [Nat.eq_zero_of_le_zero hv])
  have up : (i+t).val+1 < p := by
    have := (i+t).val_lt
    by_contra! le
    exact nz' (by rw [at_end (show (i+t).val+1 = p by omega), neg_add_cancel])
  unfold Start at a
  by_cases l : S (i+t-1)
  · have s : Start (i+t+1) := by unfold Start; rw [val_inc up]; omega
    have tail : ¬ S (i+t+1+1) := by
      intro hr
      exact h.diff hr l (by convert three using 1; ring)
    refine ⟨_,_,_, Or.inr (Or.inr rfl), parallel s o' tail ?_⟩
    rw [show i+t+1-i = t+1 by ring]
    exact ⟨plus, Or.inl (by simpa using st)⟩
  · have s : Start (i+t-1) := by
      have v := ZMod.val_natCast_of_lt (show (i+t).val - 1 < p by omega)
      rw [Nat.cast_sub lo, ZMod.natCast_zmod_val, Nat.cast_one] at v
      unfold Start
      omega
    refine ⟨_,_,_, Or.inr (Or.inl rfl), parallel s l (by simpa using o) ?_⟩
    rw [show i+t-1-i = t-1 by ring]
    exact ⟨minus, Or.inr (by simpa using st)⟩

theorem donors (h : Holes S) (odd : p%2 = 1) (two : S 2)
    (cases : ¬ S 3 ∨ Rigid S ∨ ∃ t, S t ∧ ¬ S (t-1) ∧ ¬ S (t+1)) :
    ∃ t, ∀ i, Bad S i → ∃ j u v, Window t i j ∧ Donor S i j u v := by
  by_cases three : S 3
  · rcases cases with no | r | ⟨t,st,l,u⟩
    · contradiction
    · exact ⟨0, fun i b => (rigid_clean h odd two three r i b).elim⟩
    · exact ⟨t, fun _ b => translated h three st l u b⟩
  · exact ⟨2, fun _ b => ⟨_,_,_, Or.inl rfl, adjacent h odd two three b⟩⟩

end PrimeCirculants
