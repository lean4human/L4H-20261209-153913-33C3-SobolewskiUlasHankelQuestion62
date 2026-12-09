import Mathlib

/-- The polynomial obtained by weighting the binary digits by successive powers of X. -/
noncomputable def SobolewskiUlasHankelQuestion62.digitPolynomial (u : ℕ) : Polynomial ℂ :=
  ((Nat.digits 2 u).mapIdx fun j d => Polynomial.C (d : ℂ) * Polynomial.X ^ j).sum

/-- The size-n Hankel determinant as a polynomial over ℂ. -/
noncomputable def SobolewskiUlasHankelQuestion62.hankelPolynomial (n : ℕ) : Polynomial ℂ :=
  (Matrix.of fun i j : Fin n =>
    SobolewskiUlasHankelQuestion62.digitPolynomial (i.val + j.val)).det

/-- Sobolewski and Ulas, Question 6.2. -/
def wishpool_target_prop : Prop :=
  ∃ n : ℕ, ∃ z : ℂ,
    let p := SobolewskiUlasHankelQuestion62.hankelPolynomial n
    2 ≤ n ∧ z ≠ 0 ∧
      (¬ ∃ d : ℕ, 0 < d ∧ (z / 2) ^ d = 1) ∧
      p.eval z = 0 ∧ p.derivative.eval z = 0
