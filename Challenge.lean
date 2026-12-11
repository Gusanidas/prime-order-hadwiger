module

public import Mathlib

public section

/-!
# Hadwiger's conjecture for vertex-transitive graphs of prime order with independence number at most 2

**AI-assisted work.** The proof and all the Lean code in this repository were written by AI agents
(OpenAI's Codex and Anthropic's Claude) directed by the author. No human mathematician has
refereed the statements or the proof. The README and `formalization.yaml` give the details.

Hadwiger's conjecture says that every graph `G` has the complete graph on `χ(G)` vertices as a
minor. The four theorems below prove it, with branch sets of at most two vertices, for every
vertex-transitive graph of prime order with independence number at most 2:

* `prime_transitive_hadwiger`, `prime_transitive_tiling`: for a graph on any finite vertex type;
* `prime_circulant_hadwiger`, `prime_circulant_tiling`: for Mathlib's circulant graphs on `ZMod p`,
  `p` prime, which are the Cayley graphs of the group of order `p`.

## How to read the statements

Everything used is a Mathlib definition; this file defines nothing.

* `G.indepNum` is the independence number `α(G)` and `G.chromaticNumber` the chromatic number
  `χ(G)`. The latter has values in `ℕ∞`, so "`χ(G) = n`" is written `G.chromaticNumber = ↑n`.
* `∀ x y, ∃ e : G ≃g G, e x = y` says that `G` is vertex-transitive (`G ≃g G` is the type of
  automorphisms of `G`).
* `SimpleGraph.circulantGraph s`, for a set `s` of elements of `ZMod p`, is the graph on `ZMod p`
  in which distinct `x` and `y` are adjacent exactly when `x - y ∈ s` or `y - x ∈ s`. So `s` need
  not be symmetric and may contain `0`.
* `⊤` is the complete graph, so `G ≠ ⊤` says that `G` is not complete.

Mathlib has no definition of a graph minor, so the statements spell one out. `G` has `K_n` as a
minor exactly when there are `n` sets of vertices `B 0, …, B (n-1)` (the *branch sets*) with:

* `(G.induce (B i)).Connected`: `B i` induces a connected subgraph. Mathlib's `Connected` includes
  having at least one vertex, so every `B i` is nonempty.
* `Disjoint (B i) (B j)` for `i ≠ j`: the branch sets are pairwise disjoint.
* `∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y` for `i ≠ j`: an edge of `G` joins any two branch sets.

The statements add `(B i).card ≤ 2`, which is more than a minor needs. With connectedness it says
that each `B i` is one vertex or two adjacent vertices.

## Where the question comes from

Costa, Luu, Wood and Yip (arXiv:2512.17114v2, Question 4.7) ask whether the complement of a Cayley
graph `Cay(Γ, S)` on an abelian group `Γ` has a `K_χ` minor when `S` is inverse-closed, generating,
sum-free-maximal and does not contain `0`. They record this as open even for the group of odd
prime order. Such a complement is a circulant graph on `ZMod p` with independence number at most
2, because a Cayley graph with a sum-free connection set has no triangle. So
`prime_circulant_hadwiger` answers the prime-order case: yes, and maximality of `S` is not needed.
Branch sets of size at most 2 are what Conjecture 1.10 of the same paper, attributed there to
Seymour, asks for. The passage from `S` to the circulant graph is not formalized here.

## Scope

The vertex type `V` is a `Type` in the lowest universe. Nothing is lost: every finite graph is
isomorphic to a graph on `Fin n`. Nothing is claimed for graphs of composite order or for graphs
that are not vertex-transitive.
-/

namespace PrimeOrderHadwiger

open SimpleGraph

/-- **Hadwiger's conjecture for vertex-transitive graphs of prime order with `α ≤ 2`.**

Let `G` be a finite graph with a prime number of vertices, vertex-transitive (`ht`), with
independence number at most 2 (`hα`). Then, with `n = χ(G)`, there are `n` branch sets `B i` of at
most two vertices each, every one inducing a connected subgraph, pairwise disjoint, and with an
edge of `G` between any two of them. In other words `G` has a `K_{χ(G)}` minor in which each
branch set is a vertex or an edge.

Complete graphs and the order 2 are included. -/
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
  sorry

/-- **The chromatic number and a spanning model, for odd prime order.**

Let `G` be as in `prime_transitive_hadwiger`, of odd order `p` (`hodd`) and not complete (`hG`).
Then `χ(G) = (p + 1) / 2`, written here as `p / 2 + 1` with division of natural numbers rounding
down. Moreover `G` has a `K_{χ(G)}` minor whose branch sets cover all the vertices: the branch set
`B 0` is a single vertex and each of the other `(p - 1) / 2` branch sets has exactly two vertices,
which are adjacent because the branch set induces a connected subgraph. -/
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
  sorry

/-- **Hadwiger's conjecture for circulant graphs of prime order with `α ≤ 2`.**

Let `p` be prime and `s` any set of elements of `ZMod p`. If the circulant graph with jump set `s`
has independence number at most 2, then it has a `K_{χ}` minor, `χ` its chromatic number, in
which each branch set is a vertex or an edge.

Every Cayley graph of the group of order `p` is of this form, and so is the complement of one:
the complement of the circulant graph with jump set `s` is the circulant graph whose jump set is
the complement of `s ∪ (-s)`. This is the special case of `prime_transitive_hadwiger` in which the
translations `x ↦ x + a` are the automorphisms used. -/
theorem prime_circulant_hadwiger {p : ℕ} [Fact p.Prime] (s : Set (ZMod p))
    (hα : (circulantGraph s).indepNum ≤ 2) :
    ∃ (n : ℕ) (B : Fin n → Finset (ZMod p)),
      (circulantGraph s).chromaticNumber = (n : ℕ∞) ∧
      (∀ i, (B i).card ≤ 2) ∧
      (∀ i, ((circulantGraph s).induce (B i : Set (ZMod p))).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, (circulantGraph s).Adj x y) := by
  sorry

/-- **The chromatic number and a spanning model, for circulant graphs of odd prime order.**

Let `p` be an odd prime and let the circulant graph on `ZMod p` with jump set `s` have
independence number at most 2 and not be complete. Then its chromatic number is `(p + 1) / 2`
(written `p / 2 + 1`), and it has a `K_{(p + 1) / 2}` minor whose branch sets cover `ZMod p`: the
branch set `B 0` is `{0}` and each of the other `(p - 1) / 2` branch sets has exactly two vertices,
which are adjacent. -/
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
  sorry

end PrimeOrderHadwiger
