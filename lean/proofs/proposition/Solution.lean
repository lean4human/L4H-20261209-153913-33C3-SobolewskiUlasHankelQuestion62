import Target

open Polynomial Matrix
open SobolewskiUlasHankelQuestion62

private def v0 : Fin 55 → ℤ :=
  ![
    -3, 2, 1, 0, -1, 1, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, -3, 2, 1, 0, -1, 1,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8,
    -5, -2, 0, 2, -2, -2, 0, 2, -1, 0, 0,
    0, 0, 0, 0, -3, 2, 1, 0, -1, 1, 1]

private def v1 : Fin 55 → ℤ :=
  ![
    -19, 14, 3, 0, -4, 5, 3, 0, -2, 1, 0,
    0, 0, 0, 0, 0, -8, 7, 0, 0, -1, 2,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32,
    -25, -3, 0, 5, -7, -3, 0, 7, -5, 0, 0,
    0, 0, 0, 0, -8, 7, 0, 0, -1, 2, 0]

private def valAt (u : ℕ) : ℤ :=
  ((Nat.digits 2 u).zipIdx.map fun (d, j) => (d : ℤ) * (-1) ^ j).sum

private def derivAt (u : ℕ) : ℤ :=
  ((Nat.digits 2 u).zipIdx.map fun (d, j) => (d : ℤ) * j * (-1) ^ (j - 1)).sum

private theorem castList (l : List ℕ) :
    (l : List ℂ) = List.map (fun d : ℕ => (d : ℂ)) l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    exact congrArg (List.cons (d : ℂ)) ih

private theorem digitPolyEq (u : ℕ) :
    digitPolynomial u =
      ((Nat.digits 2 u).zipIdx.map fun p : ℕ × ℕ => C (p.1 : ℂ) * X ^ p.2).sum := by
  unfold digitPolynomial
  rw [castList (Nat.digits 2 u), List.mapIdx_eq_zipIdx_map, List.zipIdx_map, List.map_map]
  rfl

private theorem digitEval (u : ℕ) :
    (digitPolynomial u).eval (-1) = (valAt u : ℂ) := by
  rw [digitPolyEq]
  unfold valAt
  generalize (Nat.digits 2 u).zipIdx = l
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨d, j⟩ := a
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      Polynomial.eval_add, ih, Int.cast_add]
    simp

private theorem digitDerivative (u : ℕ) :
    (digitPolynomial u).derivative.eval (-1) = (derivAt u : ℂ) := by
  rw [digitPolyEq]
  unfold derivAt
  generalize (Nat.digits 2 u).zipIdx = l
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨d, j⟩ := a
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      Polynomial.derivative_add, Polynomial.eval_add, ih, Int.cast_add]
    simp [Polynomial.derivative_X_pow, mul_assoc]

-- The checked first two Taylor coefficients of the matrix-vector product.
private theorem checkedRows (i : Fin 55) :
    (∑ j : Fin 55, valAt (i.val + j.val) * v0 j) = 0 ∧
    (∑ j : Fin 55, (derivAt (i.val + j.val) * v0 j +
      valAt (i.val + j.val) * v1 j)) = 0 := by
  fin_cases i <;> decide +kernel

private noncomputable def matP : Matrix (Fin 55) (Fin 55) ℂ[X] :=
  Matrix.of fun i j => digitPolynomial (i.val + j.val)

private noncomputable def vecP (i : Fin 55) : ℂ[X] :=
  C (v0 i : ℂ) + (X + 1) * C (v1 i : ℂ)

private theorem vecLast : vecP 54 = 1 := by
  have h0 : v0 54 = 1 := by decide
  have h1 : v1 54 = 0 := by decide
  simp [vecP, h0, h1]

private theorem vecEval (i : Fin 55) : (vecP i).eval (-1) = (v0 i : ℂ) := by
  simp [vecP, Polynomial.eval_add, Polynomial.eval_mul]

private theorem vecDerivative (i : Fin 55) :
    (vecP i).derivative.eval (-1) = (v1 i : ℂ) := by
  simp [vecP, Polynomial.derivative_add, Polynomial.derivative_mul]

private theorem rowEval (i : Fin 55) : ((matP *ᵥ vecP) i).eval (-1) = 0 := by
  change (∑ j : Fin 55, matP i j * vecP j).eval (-1) = 0
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, matP, Matrix.of_apply, digitEval, vecEval]
  exact_mod_cast (checkedRows i).1

private theorem rowDerivative (i : Fin 55) :
    ((matP *ᵥ vecP) i).derivative.eval (-1) = 0 := by
  change (∑ j : Fin 55, matP i j * vecP j).derivative.eval (-1) = 0
  rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    matP, Matrix.of_apply, digitEval, digitDerivative, vecEval, vecDerivative]
  exact_mod_cast (checkedRows i).2

private theorem determinantVanishes {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ[X])
    (v : Fin n → ℂ[X]) (k : Fin n) (hk : v k = 1)
    (hv : ∀ i, ((M *ᵥ v) i).eval (-1) = 0)
    (hd : ∀ i, ((M *ᵥ v) i).derivative.eval (-1) = 0) :
    M.det.eval (-1) = 0 ∧ M.det.derivative.eval (-1) = 0 := by
  have hId : M.det = (M.adjugate *ᵥ (M *ᵥ v)) k := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    change M.det = M.det * v k
    rw [hk, mul_one]
  rw [hId]
  constructor
  · change (∑ j : Fin n, M.adjugate k j * ((M *ᵥ v) j)).eval (-1) = 0
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, hv, mul_zero, Finset.sum_const_zero]
  · change (∑ j : Fin n, M.adjugate k j * ((M *ᵥ v) j)).derivative.eval (-1) = 0
    rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
    simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      hv, hd, mul_zero, add_zero, Finset.sum_const_zero]

private theorem vanishing :
    matP.det.eval (-1) = 0 ∧ matP.det.derivative.eval (-1) = 0 :=
  determinantVanishes matP vecP 54 vecLast rowEval rowDerivative

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨55, -1, by decide, by norm_num, ?_, vanishing.1, vanishing.2⟩
  rintro ⟨d, hd, hp⟩
  have hnorm := congrArg norm hp
  simp only [norm_pow, norm_div, norm_neg, norm_one, Complex.norm_two] at hnorm
  have hlt : (1 / 2 : ℝ) ^ d < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hd)
  linarith
