module

public import PrimeCirculants.Minor
public import Mathlib.Combinatorics.SimpleGraph.Circulant

@[expose] public section

/-!
# Shallow clique minors in prime-order circulants

The main statement is `PrimeCirculants.prime_circulant_hadwiger`.
For noncomplete circulants of odd prime order, `prime_circulant_tiling`
also computes the chromatic number and certifies an exact partition.
-/

namespace PrimeCirculants
open SimpleGraph Finset
variable {p : ℕ} [Fact p.Prime] {G : SimpleGraph (ZMod p)}

lemma circulant_jumps {A : Type} [AddCommGroup A] (s : Set A) : Circulant (circulantGraph s) := by
  intro x y
  simpa [sub_eq_add_neg] using
    (circulantGraph_adj_translate (s := s) (u := x) (v := y) (d := -x)).symm

theorem odd_case (c : Circulant G) (al : G.indepNum ≤ 2) (nc : G ≠ ⊤)
    (odd : p%2 = 1) :
    G.chromaticNumber = ↑(p/2 + 1 : ℕ) ∧ Tiling G := by
  have hp := (Fact.out : p.Prime).two_le
  have ht : (2 : ZMod p) ≠ 0 := by
    have v : (2 : ZMod p).val = 2 := by
      simpa using ZMod.val_natCast_of_lt (show 2 < p by omega)
    intro e
    simp [e] at v
  obtain ⟨d,nd,⟨P⟩⟩ := normalized_model (missing_holes c al) odd ht (missing_exists c nc)
  exact ⟨chromatic c al nc odd, tiling_of_pairs c odd nd P⟩

private theorem two_empty (c : Circulant G) (nc : G ≠ ⊤) (hp : p = 2) : G = ⊥ := by
  obtain ⟨a,ha⟩ := missing_exists c nc
  have v (x : ZMod p) (nx : x ≠ 0) : x.val = 1 := by
    have hx := x.val_lt
    have nz : x.val ≠ 0 := fun e => nx (ZMod.val_injective p (by simpa using e))
    omega
  apply eq_bot_iff_forall_not_adj.mpr
  intro x y adj
  have eq : y-x = a := ZMod.val_injective p
    ((v _ (sub_ne_zero.mpr adj.ne.symm)).trans (v _ ha.1).symm)
  exact ha.2 (eq ▸ (c x y).mp adj)

omit [Fact p.Prime] in
private theorem singleton_model {n : ℕ} (f : Fin n → ZMod p)
    (complete : ∀ i j, i ≠ j → G.Adj (f i) (f j)) : Nonempty (ShallowModel G n) := by
  refine ⟨⟨fun i => {f i},fun i => by simp,fun i => single_connected G _,?_,?_⟩⟩
  · exact fun i j ne => Finset.disjoint_singleton.mpr (complete i j ne).ne
  · exact fun i j ne => ⟨_,mem_singleton_self _,_,mem_singleton_self _,complete i j ne⟩

/-- The statement for any graph whose adjacency is invariant under translations. -/
theorem hadwiger (c : Circulant G) (al : G.indepNum ≤ 2) :
    ∃ n : ℕ, G.chromaticNumber = ↑n ∧ Nonempty (ShallowModel G n) := by
  by_cases nc : G = ⊤
  · subst G
    let f := (Fintype.equivFin (ZMod p)).symm
    exact ⟨_,chromaticNumber_top,singleton_model f fun i j ne =>
      (top_adj _ _).mpr (fun e => ne (f.injective e))⟩
  rcases (Fact.out : p.Prime).eq_two_or_odd with hp|odd
  · refine ⟨1,?_,singleton_model (fun _ => 0) (fun i j ne => (ne (Subsingleton.elim i j)).elim)⟩
    rw [Nat.cast_one, chromaticNumber_eq_one_iff]
    exact ⟨two_empty c nc hp,inferInstance⟩
  · obtain ⟨chi,M,_⟩ := odd_case c al nc odd
    exact ⟨_,chi,⟨M⟩⟩

/-- The jump set is arbitrary. Mathlib symmetrizes the jumps and removes loops. -/
theorem prime_circulant_hadwiger (s : Set (ZMod p))
    (al : (circulantGraph s).indepNum ≤ 2) :
    ∃ n : ℕ, (circulantGraph s).chromaticNumber = ↑n ∧
      Nonempty (ShallowModel (circulantGraph s) n) :=
  hadwiger (circulant_jumps s) al

/-- Exactly one singleton, all remaining branches edges, covering the vertices. -/
theorem prime_circulant_tiling (s : Set (ZMod p))
    (al : (circulantGraph s).indepNum ≤ 2) (nc : circulantGraph s ≠ ⊤) (odd : p%2 = 1) :
    (circulantGraph s).chromaticNumber = ↑(p/2 + 1 : ℕ) ∧ Tiling (circulantGraph s) :=
  odd_case (circulant_jumps s) al nc odd

end PrimeCirculants
