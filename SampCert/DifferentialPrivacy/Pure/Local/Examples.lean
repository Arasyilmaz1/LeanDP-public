import SampCert

namespace Examples

/- The simplest tactic is `rfl`, which handles definitional equality -/
lemma two_plus_two : 2 + 2 = 4 := rfl

/- Once we have the above lemma, we can use it to prove other lemmas: -/
lemma two_plus_two' : 4 = 2 + 2 := (Eq.symm two_plus_two)

lemma real_add_pres_eq (a b c : ℝ): a = b → a + c = b + c := by
  intro h
  rewrite [h]
  rfl
  /- We could also do `rw[h]` instead of `rewrite`, which automatically uses `rfl` to close the goal -/

/- If our goal is `B`, and we know that `A → B` then the `apply` tactic says that it's enough to prove `A` -/
lemma silly_arithmetic (c : ℝ): (2 *2 - 1) + c = 3 + c := by
  apply real_add_pres_eq
  ring

/- Propositions are types in Lean! -/

def List.head_add_1 (l : List ℕ) (h : l ≠ []) := ((List.head l h) + 1) :: (List.tail l)

/- First, notice that we are using a dependent type: List ℕ -/

/- What is the type of the function List.head_add_1? Is it List ℕ → List ℕ? -/

#check List.head_add_1

/- `l ≠ []` is a type, and an inhabitant of this type is a proof that `l` is not empty! -/

/- Add proof of irrationality of sqrt(2) -/
end Examples
