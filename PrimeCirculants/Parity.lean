module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace PrimeCirculants

variable {n : ℕ}

/-- Reduction modulo two for an even cyclic group. -/
def parityMap (hn : Even n) : ZMod n →+* ZMod 2 :=
  ZMod.castHom hn.two_dvd (ZMod 2)

theorem even_order_of_odd_step {A : Type} [AddGroup A] (π : A →+ ZMod 2) (s : A) (hs : π s ≠ 0) :
    Even (addOrderOf s) := by
  have h := congrArg π (addOrderOf_nsmul_eq_zero s)
  rw [map_nsmul, map_zero, nsmul_eq_mul] at h
  exact ZMod.natCast_eq_zero_iff_even.mp ((mul_eq_zero.mp h).resolve_right hs)

/-- Every even residue has a half of even additive order. If one half has odd order,
adding the involution gives another half whose order is twice as large. -/
theorem exists_even_order_half [NeZero n] (hn : Even n) (s : ZMod n)
    (hs : parityMap hn s = 0) : ∃ d, d + d = s ∧ Even (addOrderOf d) := by
  have hsval : (s.val : ZMod 2) = 0 := by
    simpa only [← map_natCast (parityMap hn) s.val, ZMod.natCast_zmod_val] using hs
  obtain ⟨a, ha⟩ := ZMod.natCast_eq_zero_iff_even.mp hsval
  have half : (a : ZMod n) + a = s := by
    rw [← Nat.cast_add, ← ha, ZMod.natCast_zmod_val]
  by_cases h : Even (addOrderOf (a : ZMod n))
  · exact ⟨a, half, h⟩
  obtain ⟨k, hk⟩ := hn
  have positive : 0 < n := NeZero.pos n
  have invol : (k : ZMod n) + k = 0 := by
    rw [← Nat.cast_add, ← hk, ZMod.natCast_self]
  have knz : (k : ZMod n) ≠ 0 := by
    intro hz
    have hkz := (ZMod.val_eq_zero (k : ZMod n)).mpr hz
    rw [ZMod.val_natCast_of_lt (show k < n by omega)] at hkz
    omega
  have order : addOrderOf (k : ZMod n) = 2 :=
    addOrderOf_eq_prime (by simpa only [two_nsmul] using invol) knz
  refine ⟨(a : ZMod n) + k, ?_, ?_⟩
  · calc
      _ = ((a : ZMod n) + a) + (k + k) := by ac_rfl
      _ = s := by rw [half, invol, add_zero]
  · have cop : (addOrderOf (a : ZMod n)).Coprime (addOrderOf (k : ZMod n)) := by
      rw [order, Nat.coprime_two_right]
      exact Nat.not_even_iff_odd.mp h
    have comm : AddCommute (a : ZMod n) k := add_comm ..
    rw [comm.addOrderOf_add_eq_mul_addOrderOf_of_coprime cop, order]
    exact even_iff_two_dvd.mpr (dvd_mul_left ..)

end PrimeCirculants
