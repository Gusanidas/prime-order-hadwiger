module

public import PrimeCirculants.Rigid
public import Mathlib.Tactic.Abel

@[expose] public section

namespace PrimeCirculants
variable {A : Type} [AddCommGroup A] {S : A → Prop}

/-- Each point of the hole set has a neighbour in one of the two step directions. -/
def MatchesStep (S : A → Prop) (a : A) : Prop :=
  ∀ x, S x → S (x + a) ∨ S (x - a)

private lemma opposite_signs_impossible (h : Holes S) {a b x : A}
    (hab : S (a + b)) (ha : S (x + a)) (hb : S (x - b)) : False :=
  h.diff ha hb (by rwa [show (x + a) - (x - b) = a + b by abel])

private lemma step_difference_mem (h : Holes S) {a b x : A}
    (ha : MatchesStep S a) (hb : MatchesStep S b) (hab : S (a + b)) (hx : S x) :
    S (x + (a - b)) := by
  rcases ha x hx with pos | neg
  · rcases hb (x + a) pos with turn | back
    · exact (opposite_signs_impossible h (a := b) (b := a) (by rwa [add_comm])
        turn (by simpa using hx)).elim
    · simpa only [add_sub_assoc] using back
  · have xb : S (x - b) := (hb x hx).resolve_left fun plus =>
      opposite_signs_impossible h (by rwa [add_comm]) plus neg
    rcases ha (x - b) xb with back | turn
    · rwa [show x + (a - b) = (x - b) + a by abel]
    · exact (opposite_signs_impossible h (a := b) (b := a) (by rwa [add_comm])
        (by simpa using hx) turn).elim

/-- If two matched steps sum to a hole, their difference is a period of the hole set.
In particular, any two distinct half-steps from a full coset as in note 22 give
a nonzero period. -/
theorem matched_step_period (h : Holes S) {a b : A} (ha : MatchesStep S a)
    (hb : MatchesStep S b) (hab : S (a + b)) (x : A) :
    S (x + (a - b)) ↔ S x := by
  refine ⟨fun hx => ?_, step_difference_mem h ha hb hab⟩
  have back := step_difference_mem h hb ha (by rwa [add_comm]) hx
  rwa [show (x + (a - b)) + (b - a) = x by abel] at back

/-- A same-sign turn in the two-direction matching forces the fourth corner.
The orientation condition is obtained by matching the hole b+b along step a. -/
theorem matched_step_square (h : Holes S) {a b x : A} (hb : MatchesStep S b)
    (orientation : S (b + b - a)) (xa : S (x + a)) (xb : S (x + b)) :
    S (x + a + b) := by
  apply (hb (x + a) xa).resolve_right
  intro bad
  exact h.diff xb bad (by rwa [show (x + b) - (x + a - b) = b + b - a by abel])

end PrimeCirculants
