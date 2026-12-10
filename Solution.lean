module

public import Mathlib
public import PrimeCirculants

public section

/-!
# Proofs of the statements in `Challenge.lean`

Each theorem below has the same name and the same statement as its counterpart in
`Challenge.lean`. The mathematics is in the library `PrimeCirculants`, which proves the same
results with the branch sets packaged in the structure `PrimeCirculants.ShallowModel`
(`PrimeCirculants/Minor.lean`). The proofs here only unpack that structure into the explicit
conditions of the Challenge.

| Here | Proved in the library as |
| --- | --- |
| `prime_transitive_hadwiger` | `PrimeCirculants.prime_transitive_hadwiger` (`PrimeCirculants/Transitive.lean`) |
| `prime_transitive_tiling` | `PrimeCirculants.prime_transitive_tiling` (`PrimeCirculants/Transitive.lean`) |
| `prime_circulant_hadwiger` | `PrimeCirculants.prime_circulant_hadwiger` (`PrimeCirculants/Main.lean`) |
| `prime_circulant_tiling` | `PrimeCirculants.prime_circulant_tiling` (`PrimeCirculants/Main.lean`) |

Like the rest of the repository, this file was produced with AI assistance (OpenAI's Codex and
Anthropic's Claude). The README gives the details.
-/

namespace PrimeOrderHadwiger

open SimpleGraph

theorem prime_transitive_hadwiger {V : Type} [Fintype V] {G : SimpleGraph V}
    (hp : (Fintype.card V).Prime)
    (ht : ∀ x y : V, ∃ e : G ≃g G, e x = y)
    (hα : G.indepNum ≤ 2) :
    ∃ (n : ℕ) (B : Fin n → Finset V),
      G.chromaticNumber = (n : ℕ∞) ∧
      (∀ i, (B i).card ≤ 2) ∧
      (∀ i, (G.induce (B i : Set V)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) := by
  obtain ⟨n, hχ, ⟨M⟩⟩ := PrimeCirculants.prime_transitive_hadwiger hp ht hα
  exact ⟨n, M.branch, hχ, M.small, M.connected, M.disjoint, M.touch⟩

theorem prime_transitive_tiling {V : Type} [Fintype V] {G : SimpleGraph V}
    (hp : (Fintype.card V).Prime)
    (ht : ∀ x y : V, ∃ e : G ≃g G, e x = y)
    (hα : G.indepNum ≤ 2) (hG : G ≠ ⊤) (hodd : Fintype.card V % 2 = 1) :
    G.chromaticNumber = ((Fintype.card V / 2 + 1 : ℕ) : ℕ∞) ∧
    ∃ B : Fin (Fintype.card V / 2 + 1) → Finset V,
      (B 0).card = 1 ∧
      (∀ i : Fin (Fintype.card V / 2), (B i.succ).card = 2) ∧
      (∀ v : V, ∃ i, v ∈ B i) ∧
      (∀ i, (G.induce (B i : Set V)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) := by
  obtain ⟨hχ, M, h0, h2, hcover⟩ :=
    PrimeCirculants.prime_transitive_tiling hp ht hα hG hodd
  exact ⟨hχ, M.branch, h0, h2, hcover, M.connected, M.disjoint, M.touch⟩

theorem prime_circulant_hadwiger {p : ℕ} [Fact p.Prime] (s : Set (ZMod p))
    (hα : (circulantGraph s).indepNum ≤ 2) :
    ∃ (n : ℕ) (B : Fin n → Finset (ZMod p)),
      (circulantGraph s).chromaticNumber = (n : ℕ∞) ∧
      (∀ i, (B i).card ≤ 2) ∧
      (∀ i, ((circulantGraph s).induce (B i : Set (ZMod p))).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, (circulantGraph s).Adj x y) := by
  obtain ⟨n, hχ, ⟨M⟩⟩ := PrimeCirculants.prime_circulant_hadwiger s hα
  exact ⟨n, M.branch, hχ, M.small, M.connected, M.disjoint, M.touch⟩

theorem prime_circulant_tiling {p : ℕ} [Fact p.Prime] (s : Set (ZMod p))
    (hα : (circulantGraph s).indepNum ≤ 2) (hG : circulantGraph s ≠ ⊤) (hodd : p % 2 = 1) :
    (circulantGraph s).chromaticNumber = ((p / 2 + 1 : ℕ) : ℕ∞) ∧
    ∃ B : Fin (p / 2 + 1) → Finset (ZMod p),
      B 0 = {0} ∧
      (∀ i : Fin (p / 2), (B i.succ).card = 2) ∧
      (∀ v : ZMod p, ∃ i, v ∈ B i) ∧
      (∀ i, ((circulantGraph s).induce (B i : Set (ZMod p))).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, (circulantGraph s).Adj x y) := by
  obtain ⟨hχ, M, h0, h2, hcover⟩ :=
    PrimeCirculants.prime_circulant_tiling s hα hG hodd
  refine ⟨hχ, M.branch, h0, h2, fun v => ?_, M.connected, M.disjoint, M.touch⟩
  have hv : v ∈ Finset.univ.biUnion M.branch := by rw [hcover]; exact Finset.mem_univ v
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hv
  exact ⟨i, hi⟩

end PrimeOrderHadwiger
