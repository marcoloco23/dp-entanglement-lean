import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Entrywise exponentials and entrywise multipliers of positive semidefinite matrices

The Schur-product step behind the separability criterion: a density matrix that evolves by
entrywise multiplication with `exp (t * Λ i j)` stays positive when the kernel `Λ` is positive
semidefinite.

Proved here, in plain words (`𝕜` is `ℝ` or `ℂ`, the index type `ι` is finite):

* every entrywise power of a positive semidefinite matrix is positive semidefinite
  (`PosSemidef.hadamardPow`), by induction from the Schur product theorem;
* the entrywise exponential of a positive semidefinite matrix is positive semidefinite
  (`PosSemidef.entrywiseExp`). The proof is the full limit, not only the Taylor partial sums:
  the quadratic form of the entrywise exponential is the sum of the exponential series of the
  quadratic forms of the entrywise powers, each term is nonnegative, and a convergent series of
  nonnegative terms has a nonnegative sum;
* the same statement written with `Real.exp` for a real symmetric positive semidefinite kernel
  (`PosSemidef.entrywise_real_exp`) and with `Complex.exp` for a complex Hermitian one
  (`PosSemidef.entrywise_complex_exp`);
* entrywise multiplication by a positive semidefinite multiplier preserves positivity
  (`PosSemidef.hadamard_multiplier`, a restatement of Mathlib's Schur product theorem);
* the combination the physics uses: for `ρ` and `Λ` positive semidefinite and `t ≥ 0`, the
  matrix with entries `ρ i j * exp (t * Λ i j)` is positive semidefinite
  (`PosSemidef.hadamard_exp_evolution`).
-/

open scoped ComplexOrder Nat
open Matrix

namespace Matrix

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- Entrywise (Hadamard) power of a matrix. -/
def hadamardPow (A : Matrix ι ι 𝕜) (k : ℕ) : Matrix ι ι 𝕜 :=
  of fun i j => A i j ^ k

@[simp]
theorem hadamardPow_apply (A : Matrix ι ι 𝕜) (k : ℕ) (i j : ι) :
    hadamardPow A k i j = A i j ^ k :=
  rfl

theorem hadamardPow_zero (A : Matrix ι ι 𝕜) :
    hadamardPow A 0 = vecMulVec (1 : ι → 𝕜) (star 1) := by
  ext i j
  simp [vecMulVec_apply]

theorem hadamardPow_succ (A : Matrix ι ι 𝕜) (k : ℕ) :
    hadamardPow A (k + 1) = hadamardPow A k ⊙ A := by
  ext i j
  simp [pow_succ]

/-- Entrywise powers of a positive semidefinite matrix are positive semidefinite. -/
theorem PosSemidef.hadamardPow [Finite ι] {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) (k : ℕ) :
    (A.hadamardPow k).PosSemidef := by
  induction k with
  | zero => rw [hadamardPow_zero]; exact posSemidef_vecMulVec_self_star _
  | succ k ih => rw [hadamardPow_succ]; exact ih.hadamard hA

/-- Entrywise exponential of a matrix. -/
noncomputable def entrywiseExp (A : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  of fun i j => NormedSpace.exp (A i j)

@[simp]
theorem entrywiseExp_apply (A : Matrix ι ι 𝕜) (i j : ι) :
    entrywiseExp A i j = NormedSpace.exp (A i j) :=
  rfl

/-- Entrywise multiplication by a positive semidefinite multiplier preserves positivity
(Schur product theorem). -/
theorem PosSemidef.hadamard_multiplier {ρ K : Matrix ι ι 𝕜} (hρ : ρ.PosSemidef)
    (hK : K.PosSemidef) : (ρ ⊙ K).PosSemidef :=
  hρ.hadamard hK

variable [Fintype ι]

/-- The quadratic form of the entrywise exponential is the exponential series of the quadratic
forms of the entrywise powers. -/
theorem hasSum_dotProduct_entrywiseExp (A : Matrix ι ι 𝕜) (x : ι → 𝕜) :
    HasSum (fun k : ℕ => (star x ⬝ᵥ (A.hadamardPow k *ᵥ x)) * ((k ! : ℝ)⁻¹ : ℝ))
      (star x ⬝ᵥ (A.entrywiseExp *ᵥ x)) := by
  have h := hasSum_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    (hasSum_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      (NormedSpace.expSeries_div_hasSum_exp (A i j)).mul_right (x j)).mul_left (star x i)
  convert h using 1
  · ext k
    simp only [dotProduct, mulVec, hadamardPow_apply, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  · simp [dotProduct, mulVec]

/-- **Entrywise exponential of a positive semidefinite matrix is positive semidefinite.** -/
theorem PosSemidef.entrywiseExp {Q : Matrix ι ι 𝕜} (hQ : Q.PosSemidef) :
    Q.entrywiseExp.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    have h : star (Q j i) = Q i j := hQ.isHermitian.apply i j
    simp [conjTranspose_apply, NormedSpace.star_exp, h]
  · refine hasSum_le (fun k => ?_) hasSum_zero (hasSum_dotProduct_entrywiseExp Q x)
    exact mul_nonneg ((hQ.hadamardPow k).dotProduct_mulVec_nonneg x)
      (RCLike.ofReal_nonneg.mpr (by positivity))

/-- The Schur-product step of the criterion: for `ρ` and `Λ` positive semidefinite and `t ≥ 0`,
the entrywise evolution `ρ i j * exp (t * Λ i j)` is positive semidefinite. -/
theorem PosSemidef.hadamard_exp_evolution {ρ Λ : Matrix ι ι 𝕜} (hρ : ρ.PosSemidef)
    (hΛ : Λ.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (of fun i j => ρ i j * NormedSpace.exp ((t : 𝕜) * Λ i j)).PosSemidef := by
  have h := hρ.hadamard (hΛ.smul ht).entrywiseExp
  convert h using 1
  ext i j
  simp [Algebra.smul_def]

/-- Real symmetric positive semidefinite kernel: the matrix of `Real.exp (Q i j)` is positive
semidefinite. -/
theorem PosSemidef.entrywise_real_exp {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) :
    (of fun i j => Real.exp (Q i j)).PosSemidef := by
  simpa [Matrix.entrywiseExp, Real.exp_eq_exp_ℝ] using hQ.entrywiseExp

/-- Complex Hermitian positive semidefinite kernel: the matrix of `Complex.exp (Q i j)` is
positive semidefinite. -/
theorem PosSemidef.entrywise_complex_exp {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) :
    (of fun i j => Complex.exp (Q i j)).PosSemidef := by
  simpa [Matrix.entrywiseExp, Complex.exp_eq_exp_ℂ] using hQ.entrywiseExp

end Matrix

#print axioms Matrix.PosSemidef.hadamardPow
#print axioms Matrix.PosSemidef.entrywiseExp
#print axioms Matrix.PosSemidef.entrywise_real_exp
#print axioms Matrix.PosSemidef.entrywise_complex_exp
#print axioms Matrix.PosSemidef.hadamard_multiplier
#print axioms Matrix.PosSemidef.hadamard_exp_evolution
