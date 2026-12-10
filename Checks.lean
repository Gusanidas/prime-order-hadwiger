module

import PrimeCirculants
import Solution

/-!
# Signature and axiom checks

Building this file prints the main definitions and signatures of the library. It also checks,
with `#guard_msgs`, the axioms that each listed theorem depends on, so the build fails if one of
the lists changes. The last four checks are the theorems compared by `comparator.json`.
-/

#print PrimeCirculants.ShallowModel
#print PrimeCirculants.Tiling
#check PrimeCirculants.prime_circulant_hadwiger
#check PrimeCirculants.prime_circulant_tiling
#check PrimeCirculants.prime_transitive_hadwiger
#check PrimeCirculants.prime_transitive_tiling
#check PrimeCirculants.prime_transitive_cliqueBlowup
#check PrimeCirculants.prime_transitive_cliqueBlowup_quantitative
#check PrimeCirculants.even_step_model
#check PrimeCirculants.join_copies_hadwiger
#check PrimeCirculants.index_two_hadwiger
#check PrimeCirculants.even_circulant_hadwiger
#check PrimeCirculants.even_circulant_graph_hadwiger

/-- info: 'PrimeCirculants.prime_circulant_hadwiger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeCirculants.prime_circulant_hadwiger

/-- info: 'PrimeCirculants.prime_circulant_tiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeCirculants.prime_circulant_tiling

/-- info: 'PrimeCirculants.prime_transitive_hadwiger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeCirculants.prime_transitive_hadwiger

/-- info: 'PrimeCirculants.prime_transitive_tiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeCirculants.prime_transitive_tiling

/-- info: 'PrimeCirculants.prime_transitive_cliqueBlowup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeCirculants.prime_transitive_cliqueBlowup

/-- info: 'PrimeCirculants.prime_transitive_cliqueBlowup_quantitative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeCirculants.prime_transitive_cliqueBlowup_quantitative

/-- info: 'PrimeCirculants.even_step_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeCirculants.even_step_model

/-- info: 'PrimeCirculants.join_copies_hadwiger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeCirculants.join_copies_hadwiger

/-- info: 'PrimeCirculants.index_two_hadwiger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeCirculants.index_two_hadwiger

/-- info: 'PrimeCirculants.even_circulant_hadwiger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeCirculants.even_circulant_hadwiger

/-- info: 'PrimeCirculants.even_circulant_graph_hadwiger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeCirculants.even_circulant_graph_hadwiger

/-- info: 'PrimeCirculants.matched_step_period' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PrimeCirculants.matched_step_period

/-- info: 'PrimeCirculants.matched_step_square' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PrimeCirculants.matched_step_square

/-- info: 'PrimeOrderHadwiger.prime_transitive_hadwiger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeOrderHadwiger.prime_transitive_hadwiger

/-- info: 'PrimeOrderHadwiger.prime_transitive_tiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeOrderHadwiger.prime_transitive_tiling

/-- info: 'PrimeOrderHadwiger.prime_circulant_hadwiger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeOrderHadwiger.prime_circulant_hadwiger

/-- info: 'PrimeOrderHadwiger.prime_circulant_tiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrimeOrderHadwiger.prime_circulant_tiling
