# Hadwiger's conjecture for vertex-transitive graphs of prime order with independence number at most 2

**AI-assisted work.** The proof, the Lean code and this text were written by AI agents (OpenAI's Codex and Anthropic's Claude). The human author, Alejandro Alvarez, chose the problem, directed the agents and is responsible for the submission. No human mathematician has refereed the statements or the proof. The proof's correctness rests on Lean's kernel.

A Lean 4 proof for the [Palomar registry](https://palomar-registry.org). The statements to audit are in [`Challenge.lean`](Challenge.lean), which uses Mathlib definitions only.

## Result

Hadwiger's conjecture says that every graph $G$ has $K_{\chi(G)}$ as a minor.

Let $G$ be a vertex-transitive graph with a prime number $p$ of vertices and independence number at most 2.

1. `prime_transitive_hadwiger`: $G$ has a $K_{\chi(G)}$ minor in which every branch set is a vertex or an edge.
2. `prime_transitive_tiling`: if $p$ is odd and $G$ is not complete, then $\chi(G)=(p+1)/2$, and the branch sets can be chosen to partition $V(G)$ into one vertex and $(p-1)/2$ edges.
3. `prime_circulant_hadwiger`, `prime_circulant_tiling`: the same two statements for Mathlib's `circulantGraph s` on `ZMod p`, with any jump set `s`. In the second, the single vertex is $0$.

These are the same graphs: a vertex-transitive graph of prime order is circulant (Turner, 1967). Mathlib has no graph minors, so the statements spell out the branch sets: each connected, pairwise disjoint, pairwise joined by an edge.

## The question it answers

Costa, Luu, Wood and Yip ([arXiv:2512.17114v2](https://arxiv.org/abs/2512.17114v2), Question 4.7, page 33) ask whether the complement of $\mathrm{Cay}(\Gamma,S)$ has a $K_\chi$ minor when $\Gamma$ is an abelian group and $S$ is inverse-closed, generating and sum-free-maximal with $0\notin S$. They add that this is open even for $\Gamma=\mathbb F_p$, $p$ an odd prime.

Statement 3 answers that case: yes. The complement of $\mathrm{Cay}(\mathbb F_p,S)$ is the circulant graph whose jump set is the complement of $S\cup\{0\}$. It has independence number at most 2, because a sum-free $S$ makes $\mathrm{Cay}(\mathbb F_p,S)$ triangle-free (their Lemma 4.6). This translation is not formalized.

Only sum-freeness is used, not maximality. The branch sets have size at most 2, which is what their Conjecture 1.10, attributed to Seymour, asks for in every graph with independence number 2.

## Not claimed

- Nothing for composite order, for abelian groups that are not of prime order, or for graphs that are not vertex-transitive. Question 4.7 stays open in general.
- Not Hadwiger's conjecture in general. An OpenAI preprint of 23 September 2026 reports counterexamples with independence number at most 2 ([paper](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/A-counterexample-to-Hadwigers-conjecture-September-23-2026/paper.pdf)). It was not checked for this project and nothing here depends on it.
- Novelty. A targeted web search in December 2026 found no earlier proof for this class. No systematic literature search was made and no specialist was consulted.

## Proof outline

Files are in `PrimeCirculants/`.

1. **Reduction to $\mathbb Z/p$** (`Transitive.lean`). By the orbit-stabilizer theorem and Cauchy's theorem, the automorphism group contains an element of order $p$, which is a $p$-cycle. Labelling the vertices along it makes adjacency depend only on the difference of labels.
2. **Missing differences** (`Graph.lean`, `Main.lean`). Let $S$ be the set of nonzero differences that are not edges. Then $S=-S$, and independence number at most 2 says that $S$ is sum-free. Complete graphs and $p=2$ are handled directly. Otherwise, pairing consecutive vertices along steps of some $d\in S$ colours $G$ with $(p+1)/2$ colours, and no colour class has more than two vertices, so $\chi(G)=(p+1)/2$.
3. **Choice of scale** (`choose_step` in `Steps.lean`). Multiply all labels by a constant chosen so that $2\in S$ and one of three conditions holds: (a) $3\notin S$; (b) $S$ is *rigid*: for all $a\in S$ and $2e\in S$, one of $a+e$, $a-e$ is in $S$; (c) some $t\in S$ has $t-1\notin S$ and $t+1\notin S$. Such a constant always exists. Since $2\in S$, also $1\notin S$. Start from the vertex $0$ and the unit edges $\{i,i+1\}$ for odd $i$.
4. **Contact** (`Model.lean`). An edge $\{x,y\}$ with $y-x\notin S$ and one of $y-x\pm1$ in $S$ is joined by an edge of $G$ to every unit edge. This is where sum-freeness is used. A branch set is joined to the vertex $0$ when one of its ends is outside $S$.
5. **Repairs** (`Switch.lean`, `Packing.lean`). A unit edge is *defective* when both ends are in $S$: it is not joined to $0$. A defective edge is re-paired with a *donor*, a unit edge with both ends outside $S$, so that each of the two new edges has one end in $S$ and one outside. The three conditions on the scale supply the donors. If $3\notin S$, the donor of $\{i,i+1\}$ is the next unit edge $\{i+2,i+3\}$. If $3\in S$ and $S$ is rigid, a sum-of-squares count shows that $S$ has at most 4 elements (`rigid_bound`), and then no unit edge is defective. If $3\in S$ and (c) holds, the donor starts at $i+t$, $i+t-1$ or $i+t+1$. Two defective edges never need the same donor (`window_inj`), so all repairs are made at once.
6. **Back to $G$** (`Minor.lean`). Undo the scaling and check that the branch sets are edges of $G$, pairwise disjoint, pairwise joined, and cover all $p$ vertices.

The proof uses no computer search and no `native_decide`.

## How it was made

- The proof and the library `PrimeCirculants/` were written by an AI agent (model `gpt-6.2-astra`, in OpenAI's Codex Desktop) between 8 and 10 December 2026.
- `Challenge.lean`, `Solution.lean`, the metadata and this README were written by a second AI agent (model `claude-fable-5-2`, in Claude Code). It also read the statements against the Mathlib definitions and against the paper.
- No human wrote or refereed the proof, the Lean code or the statements.

`formalization.yaml` records the same facts in structured form.

## Files

| File | Role |
|---|---|
| [`Challenge.lean`](Challenge.lean) | The four statements, with `sorry` for each proof. Imports Mathlib only and defines nothing. |
| [`Solution.lean`](Solution.lean) | The same four statements, proved from the library. |
| [`comparator.json`](comparator.json) | Names the four theorems and the three permitted axioms. |
| [`formalization.yaml`](formalization.yaml) | Sources, authorship, automation, review status, limitations. |
| [`PrimeCirculants/`](PrimeCirculants/) | The proof library, 15 files. |
| [`Checks.lean`](Checks.lean) | Fails the build if a listed theorem uses an axiom outside the expected list. |

## Checks

- **Palomar's mechanical verification** runs on GitHub for every push to `main` ([workflow](.github/workflows/palomar-preflight.yml)); the results are under the repository's Actions tab. It passed on commit `6fab6d1`: Comparator accepted the four statements, with Lean's kernel, con-ron and nanoda. Later commits changed only prose and comments.
- **Local run**, 10 December 2026, Lean and Mathlib v4.36.0, on commit `8c061f2`: `lake build` passed, the 17 axiom guards in `Checks.lean` passed, and `lake comparator` accepted the four statements without its sandbox. Only `propext`, `Classical.choice` and `Quot.sound` are used.

To repeat:

```sh
lake exe cache get
lake build
```

On Linux with `bwrap` installed, `lake comparator` then runs the comparison as Palomar does.

## Also in the library

Three related results, not among the compared statements. Each gives a $K_\chi$ minor with branch sets of size at most 2.

- `even_circulant_graph_hadwiger`: circulant graphs of positive even order with independence number at most 2.
- `join_copies_hadwiger`: the complete join of two copies of any finite graph.
- `prime_transitive_cliqueBlowup`: uniform clique blow-ups of the graphs above.

## References

- J. Costa, E. Luu, D. R. Wood, J. H. Yip, *Verifying Hadwiger's Conjecture for Examples of Graphs with $\alpha(G)=2$*, [arXiv:2512.17114v2](https://arxiv.org/abs/2512.17114v2), 2025.
- H. Hadwiger, *Über eine Klassifikation der Streckenkomplexe*, Vierteljahrsschrift der Naturforschenden Gesellschaft in Zürich 88 (1943), 133–142.
- J. Turner, *Point-symmetric graphs with a prime number of points*, Journal of Combinatorial Theory 3 (1967), 136–145.
- OpenAI, *A counterexample to Hadwiger's conjecture*, preprint, 23 September 2026, [github.com/openai/math](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/A-counterexample-to-Hadwigers-conjecture-September-23-2026/paper.pdf).

## Licence

Copyright 2026 Alejandro Alvarez. Apache License 2.0; see [`LICENSE`](LICENSE). Mathlib and the cited papers keep their own licences.
