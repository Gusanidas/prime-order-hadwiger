module

public import PrimeCirculants.Rigid
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Translate the graph hypotheses and compute the chromatic number. -/
namespace PrimeCirculants
open SimpleGraph Finset
section
variable {A : Type} [AddCommGroup A] {G : SimpleGraph A}

/-- Adjacency depends only on the difference in the given additive coordinates. -/
def Circulant (G : SimpleGraph A) : Prop :=
  ∀ x y, G.Adj x y ↔ G.Adj 0 (y-x)

def Missing (G : SimpleGraph A) (x : A) : Prop := x ≠ 0 ∧ ¬ G.Adj 0 x

lemma missing_exists (c : Circulant G) (nc : G ≠ ⊤) : ∃ x, Missing G x := by
  by_contra no
  apply nc
  apply SimpleGraph.ext
  funext x y
  apply propext
  rw [top_adj]
  exact
    ⟨fun h => h.ne, fun e => (c x y).mpr (by
      by_contra n; exact no ⟨_,sub_ne_zero.mpr (Ne.symm e),n⟩)⟩

lemma missing_holes [Finite A] (c : Circulant G) (al : G.indepNum ≤ 2) : Holes (Missing G) where
  zero := fun h => h.1 rfl
  neg := by
    intro a ha
    refine ⟨neg_ne_zero.mpr ha.1, fun e => ha.2 ?_⟩
    exact ((c a 0).mpr (by simpa using e)).symm
  diff := by
    classical
    intro a b ha hb h
    have ab : a ≠ b := sub_ne_zero.mp h.1
    have o₁ := ha.2
    have o₂ := hb.2
    have o₃ : ¬ G.Adj b a := fun e => h.2 ((c b a).mp e)
    have o₄ : ¬ G.Adj a 0 := fun e => o₁ e.symm
    have o₅ : ¬ G.Adj b 0 := fun e => o₂ e.symm
    have o₆ : ¬ G.Adj a b := fun e => o₃ e.symm
    have independent : G.IsIndepSet (↑({a,b,0} : Finset A) : Set A) := by
      rw [isIndepSet_iff]
      intro u hu v hv huv
      simp only [mem_coe, mem_insert, mem_singleton] at hu hv
      grind
    have le := independent.card_le_indepNum.trans al
    rw [card_insert_of_notMem (by simp [ab, ha.1]), card_insert_of_notMem
      (by simp [hb.1]), card_singleton] at le
    omega

lemma adj_of_not_missing (c : Circulant G) {x y} (ne : x ≠ y)
    (n : ¬ Missing G (y-x)) : G.Adj x y :=
  (c x y).mpr (by_contra fun no => n ⟨sub_ne_zero.mpr ne.symm, no⟩)

end

variable {p : ℕ} [Fact p.Prime] {G : SimpleGraph (ZMod p)}

lemma too_few (al : G.indepNum ≤ 2) (odd : p%2 = 1) : ¬ G.Colorable (p/2) := by
  rintro ⟨C⟩
  have bound (i : Fin (p/2)) : (univ.filter fun x => C x = i).card ≤ 2 := by
    apply le_trans _ al
    apply IsIndepSet.card_le_indepNum
    simpa [Coloring.colorClass, Set.ext_iff] using C.isIndepSet_colorClass i
  have cover := card_eq_sum_card_fiberwise
    (show Set.MapsTo C (↑(univ : Finset (ZMod p))) (↑(univ : Finset (Fin (p/2)))) by simp)
  have le := cover.trans_le (sum_le_sum (fun i _ => bound i))
  simp only [card_univ, ZMod.card, sum_const, Fintype.card_fin, smul_eq_mul] at le
  omega

/-- Pair consecutive vertices in the walk of a missing step. -/
theorem chromatic (c : Circulant G) (al : G.indepNum ≤ 2)
    (nc : G ≠ ⊤) (odd : p%2 = 1) : G.chromaticNumber = ↑(p/2 + 1 : ℕ) := by
  obtain ⟨d,hd⟩ := missing_exists c nc
  rw [Nat.cast_add_one, chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨?_, too_few al odd⟩
  let label (x : ZMod p) := (x/d).val
  have restore (x) : (label x : ZMod p)*d = x := by
    simp only [label, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd.1]
  have consecutive {x y} (e : label y = label x + 1) (adj : G.Adj x y) : False := by
    have diff : y-x = d := by
      calc
        y-x = (label y : ZMod p)*d - (label x : ZMod p)*d := by rw [restore,restore]
        _ = d := by rw [e, Nat.cast_add, Nat.cast_one]; ring
    exact hd.2 (diff ▸ (c x y).mp adj)
  let col (x) : Fin (p/2+1) := ⟨label x / 2, by
    have l : label x < p := ZMod.val_lt _
    omega⟩
  refine ⟨Coloring.mk col ?_⟩
  intro x y adj eq
  have e : label x / 2 = label y / 2 := congrArg Fin.val eq
  have ne : label x ≠ label y := by
    intro he
    apply adj.ne
    calc
      x = (label x : ZMod p)*d := (restore _).symm
      _ = y := by rw [he,restore]
  rcases (show label y = label x+1 ∨ label x = label y+1 by omega) with l|r
  · exact consecutive l adj
  · exact consecutive r adj.symm

end PrimeCirculants
