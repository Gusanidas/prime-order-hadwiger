# Hadwiger's conjecture for vertex-transitive graphs of prime order with independence number at most 2

A Lean 4 proof, laid out for the [Palomar registry](https://palomar-registry.org).
The statements to audit are in [`Challenge.lean`](Challenge.lean). They use Mathlib definitions only.

Author: Alejandro Alvarez. This work was done with AI assistance: the proof and all the Lean code were written by AI agents, OpenAI's Codex and Anthropic's Claude, directed by the author. See [How this was made](#how-this-was-made).

## What is proved

Hadwiger's conjecture says that every graph $G$ has the complete graph $K_{\chi(G)}$ as a minor, where $\chi(G)$ is the chromatic number.

**Theorem 1** (`prime_transitive_hadwiger`). Let $G$ be a vertex-transitive graph with a prime number of vertices and independence number at most 2. Then $G$ has a $K_{\chi(G)}$ minor in which every branch set is a single vertex or the two ends of an edge.

**Theorem 2** (`prime_transitive_tiling`). If moreover the order $p$ is odd and $G$ is not complete, then $\chi(G)=(p+1)/2$, and the branch sets can be chosen to partition $V(G)$ into one vertex and $(p-1)/2$ edges.

**Theorems 3 and 4** (`prime_circulant_hadwiger`, `prime_circulant_tiling`). The same two statements for Mathlib's circulant graph `SimpleGraph.circulantGraph s` on `ZMod p`, for a prime `p` and any jump set `s`. In Theorem 4 the single vertex is $0$.

A vertex-transitive graph of prime order is a circulant graph (Turner, 1967), so the two pairs of theorems describe the same graphs. Theorems 1 and 2 are stated for an arbitrary finite vertex type. Theorems 3 and 4 use the concrete Mathlib graph, which is the form needed for the question below.

Mathlib has no definition of a graph minor. The statements therefore spell out the standard one: a family of $n$ branch sets, each inducing a connected subgraph, pairwise disjoint, with an edge of $G$ between any two of them. The module documentation of `Challenge.lean` explains each condition.

## The question this answers

Costa, Luu, Wood and Yip ([arXiv:2512.17114v2](https://arxiv.org/abs/2512.17114v2), Question 4.7, page 33) ask the following. Let $\Gamma$ be an abelian group and $S$ an inverse-closed generating subset with $0\notin S$ that is sum-free-maximal. Does the complement of the Cayley graph $\mathrm{Cay}(\Gamma,S)$ have a $K_\chi$ minor? They add that this is open even when $\Gamma=\mathbb F_p$ for an odd prime $p$.

Theorem 3 answers the case $\Gamma=\mathbb F_p$: yes. The translation takes two steps, neither of which is formalized.

1. The complement of $\mathrm{Cay}(\mathbb F_p,S)$ is the circulant graph on $\mathbb Z/p$ whose jump set is the complement of $S\cup\{0\}$.
2. If $S$ is sum-free, then $\mathrm{Cay}(\mathbb F_p,S)$ has no triangle (Lemma 4.6 of the paper), so its complement has independence number at most 2.

Only sum-freeness of $S$ is used. Maximality is not needed. The conclusion is also stronger than the question asks: the paper's Conjecture 1.10, which it attributes to Seymour, asks for a $K_\chi$ model with branch sets of size at most 2 in every graph with independence number 2, and Theorem 3 gives such a model for these graphs.

## What is not claimed

- Nothing about graphs of composite order, and nothing about Cayley graphs on abelian groups that are not of prime order. Question 4.7 stays open in general.
- Nothing about graphs that are not vertex-transitive.
- Not Hadwiger's conjecture in general. A preprint released by OpenAI on 23 September 2026 reports counterexamples with independence number at most 2 ([paper](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/A-counterexample-to-Hadwigers-conjecture-September-23-2026/paper.pdf)). It was not checked for this project and nothing here depends on it. If it is correct, the conjecture fails for some graphs with independence number 2, and the question is which classes satisfy it.
- No claim of novelty. A targeted web search in December 2026 found no earlier proof for this class. No systematic literature search was made and no specialist was consulted.
- No human mathematician has refereed the proof or the statements.

## Proof outline

The Lean proof follows these steps. File names are in `PrimeCirculants/`.

1. **Reduction to $\mathbb Z/p$** (`Transitive.lean`). The automorphism group acts transitively on $p$ vertices, so by the orbit-stabilizer theorem $p$ divides its order, and by Cauchy's theorem it contains an element of order $p$. That element is a $p$-cycle. Labelling the vertices along the cycle makes adjacency depend only on the difference of labels.
2. **Missing differences** (`Graph.lean`). Let $S$ be the set of nonzero differences that are *not* edges. Then $S=-S$, and independence number at most 2 says that $S$ is sum-free. Complete graphs and $p=2$ are handled directly (`Main.lean`). Otherwise $S$ is nonempty. Walking in steps of some $d\in S$ and pairing consecutive vertices colours $G$ with $(p+1)/2$ colours. No colour class has more than two vertices, so $\chi(G)=(p+1)/2$.
3. **Normalization** (`Steps.lean`). Multiply all labels by a constant so that $2\in S$. Then $1\notin S$. Start from the single vertex $0$ and the unit edges $\{i,i+1\}$ for odd $i$.
4. **Contact** (`Model.lean`). An edge $\{x,y\}$ with $y-x\notin S$ and one of $y-x\pm1$ in $S$ is joined by an edge of $G$ to every unit edge. This is where sum-freeness is used. A branch set is joined to the vertex $0$ when one of its ends is outside $S$.
5. **Repairs** (`Switch.lean`, `Packing.lean`). A unit edge is *defective* when both ends are in $S$: it is not joined to $0$. Each defective edge is re-paired with a donor edge whose ends are both outside $S$. Each of the two new edges then has one end in $S$ and one outside. Two defective edges never need the same donor (`window_inj`), so all repairs are made at once, and the new edges are pairwise disjoint and pairwise joined.
6. **The exceptional case** (`Rigid.lean`, `Steps.lean`). The choice of donor fails for one family of sets $S$, called rigid. A counting argument with sums of squares shows that a rigid $S$ has at most 4 elements, and then no unit edge is defective.
7. **Back to $G$** (`Minor.lean`). Undo the scaling, check that each pair is an edge, that the branch sets are disjoint and cover all $p$ vertices.

The proof uses no computer search and no `native_decide`.

## How this was made

This work was done with AI assistance, from OpenAI's Codex and Anthropic's Claude. The mathematics and all the Lean code were produced by these AI agents. The human author, Alejandro Alvarez, chose the problem, directed the agents and is responsible for the submission.

- The proof and the library `PrimeCirculants/` were written by an AI coding agent (model `gpt-6.2-astra`, in OpenAI's Codex Desktop) between 8 and 10 December 2026.
- `Challenge.lean`, `Solution.lean`, the metadata and this README were written by a second AI agent (model `claude-fable-5-2`, in Claude Code) on 10 December 2026. It also read the statements against the Mathlib definitions and against the paper.

`formalization.yaml` records the same facts in structured form.

## Files

| File | Role |
|---|---|
| [`Challenge.lean`](Challenge.lean) | The four statements, with `sorry` for each proof. Imports Mathlib only and defines nothing. |
| [`Solution.lean`](Solution.lean) | The same four statements, proved from the library. |
| [`comparator.json`](comparator.json) | Names the four theorems and the three permitted axioms. |
| [`formalization.yaml`](formalization.yaml) | Sources, authorship, automation, review status, limitations. |
| [`PrimeCirculants/`](PrimeCirculants/) | The proof library, 15 files. |
| [`Checks.lean`](Checks.lean) | Prints the main signatures and fails the build if any listed theorem uses an axiom outside the expected list. |
| [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) | Runs Palomar's own mechanical verification on GitHub for every push to `main`. |

The library states its theorems with a structure `PrimeCirculants.ShallowModel G n` ([`Minor.lean`](PrimeCirculants/Minor.lean)), which packages the branch sets and the four conditions. `Solution.lean` unpacks it, so the structure does not appear in `Challenge.lean`.

## Checks run before submission

Run on 10 December 2026 on a copy of this repository, with Lean v4.36.0 and Mathlib v4.36.0 (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). Mathlib was not rebuilt: an existing build of that commit was used.

| Check | Result |
|---|---|
| `lake build` (library, `Challenge`, `Solution`, `Checks`) | Passes. The only warnings are the four expected `sorry` warnings in `Challenge.lean`. |
| Axiom guards in `Checks.lean` | All 17 pass. The 15 clique-minor theorems, the four compared ones included, depend only on `propext`, `Classical.choice` and `Quot.sound`. Two auxiliary lemmas depend only on `propext`. |
| `lake comparator` of Lean v4.36.0, with `nanoda` and `con-ron` as extra kernels | Accepted. The four statements in `Solution` match those in `Challenge`, no other axiom is used, and Lean's kernel, nanoda and con-ron each accept the exported proof (con-ron: 11,400 declarations). |
| Source rules | All 19 `.lean` files start with `module`, and the longest has 169 lines. `Challenge.lean` has 169 lines, imports only `Mathlib` and declares only theorems. There is no `native_decide`, no `axiom`, and no `sorry` outside `Challenge.lean`. |
| Metadata | `formalization.yaml` validates against the v0.4 schema and was checked against Palomar's rules for sources, classification codes and the licence file. |

The comparator was run with `--inadvisably-no-sandbox`, because its sandbox needs Linux. That run is a rehearsal of Palomar's check, not a substitute for it.

Not checked:

- Palomar's own sandboxed verification.
- A build from a fresh clone with `lake exe cache get`, and a build of Mathlib from source.
- The rendering of `Challenge.lean` on the registry page.

The workflow in `.github/workflows/palomar-preflight.yml` runs Palomar's own mechanical verification on GitHub. It had not run when this commit was made.

## Reproduce

```sh
lake exe cache get
lake build
```

`lake build` compiles the library, `Challenge`, `Solution` and `Checks`. The `Challenge` target reports four expected `sorry` warnings. The `Checks` target fails if an axiom list changes.

On Linux with `bwrap` installed, Lean's own comparator can then be run as Palomar runs it:

```sh
lake comparator
```

## Other results in the library

The library also proves three related results. They are not among the compared statements.

| Theorem | Statement |
|---|---|
| `even_circulant_graph_hadwiger` | Every circulant graph of positive even order with independence number at most 2 has a $K_\chi$ minor with branch sets of size at most 2. |
| `join_copies_hadwiger` | The complete join of two copies of any finite graph has such a minor. |
| `prime_transitive_cliqueBlowup` | So does every uniform clique blow-up of a graph as in Theorem 1. |

## References

- J. Costa, E. Luu, D. R. Wood, J. H. Yip, *Verifying Hadwiger's Conjecture for Examples of Graphs with $\alpha(G)=2$*, [arXiv:2512.17114v2](https://arxiv.org/abs/2512.17114v2), 2025.
- H. Hadwiger, *Über eine Klassifikation der Streckenkomplexe*, Vierteljahrsschrift der Naturforschenden Gesellschaft in Zürich 88 (1943), 133–142.
- J. Turner, *Point-symmetric graphs with a prime number of points*, Journal of Combinatorial Theory 3 (1967), 136–145.
- OpenAI, *A counterexample to Hadwiger's conjecture*, preprint, 23 September 2026, [github.com/openai/math](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/A-counterexample-to-Hadwigers-conjecture-September-23-2026/paper.pdf).

## Licence

Copyright 2026 Alejandro Alvarez. Released under the Apache License 2.0; see [`LICENSE`](LICENSE). Mathlib and the cited papers keep their own licences.
