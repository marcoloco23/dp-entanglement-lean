import QgcLean.FirstOrder

/-!
# The two-branch case: the entangling condition, at first order

Two bodies, two branches each (`m = n = Fin 2`), in the product state with equal weights, so
that every entry of the initial density matrix is `1/4`. The generator is the one of the paper
(`criterion.tex`, Eq. (Lambda), expanded form), with the masses absorbed into the kernels and
the factor `G/ħ` absorbed into the time:

  `Λ(ab, a'b') = i (F a b - F a' b') - C (D_A [a ≠ a'] + D_B [b ≠ b'] + δ)`,
  `δ = F a b + F a' b' - F a b' - F a' b`.

Real parameters: `C` is the noise strength; `F a b` stands for `m_A m_B F(a, b)`, the Newtonian
cross kernel between branch `a` of the first body and branch `b` of the second; `DA` stands for
`m_A² D_A = m_A² (f_A(a,a) - f_A(a,a'))`, the local dephasing of the first body between its two
branches, and `DB` likewise. The dipole-dipole coupling is `ξ = F 0 0 + F 1 1 - F 0 1 - F 1 0`.

Proved here, in plain words:

* the generator is Hermitian and vanishes on the diagonal (`gen_conj`, `gen_diag`); the initial
  matrix is separable (`rho0_isSeparable`);
* for the explicit vector `χ(a,b) = (1 + C²) ξ s_a + 2 C DA (C + i) s_b`, with `s_0 = 1`,
  `s_1 = -1`, the partial transpose of the initial matrix has zero expectation
  (`quadForm_zero`), and the first-order coefficient is exactly
  `2 C DA (1 + C²) (4 C² DA DB - (1 + C²) ξ²)` (`quadForm_first`, `coeff`);
* for `C > 0`, `DA > 0` this coefficient is negative if and only if
  `4 C² DA DB < (1 + C²) ξ²` (`coeff_neg_iff`);
* for `C > 0`, `DA > 0`, `DB > 0` that polynomial condition is the same as the paper's two-branch
  condition `C / √(1 + C²) < |ξ| / (2 √(DA DB))`, canonical correlation above the threshold
  (`entangling_iff_paper`);
* under the condition, the evolved state is not separable for all `t` in some interval `(0, ε)`
  (`exists_forall_not_isSeparableMatrix`, and `…_of_paper` with the paper's form).

Only the "does entangle" direction, and only at first order: nothing is said here about times
beyond `ε`, nor about what happens when the condition fails.
-/

open scoped ComplexOrder Kronecker
open Matrix

namespace TwoBranch

/-- The dipole-dipole coupling `ξ = F 0 0 + F 1 1 - F 0 1 - F 1 0`. -/
def xi (F : Fin 2 → Fin 2 → ℝ) : ℝ :=
  F 0 0 + F 1 1 - F 0 1 - F 1 0

/-- The sign pattern of a two-branch dipole: `+1` on branch `0`, `-1` on branch `1`. -/
def sgn (a : Fin 2) : ℝ :=
  if a = 0 then 1 else -1

/-- The two-branch generator `Λ` of the paper, masses absorbed into `F`, `DA`, `DB`. -/
noncomputable def gen (C DA DB : ℝ) (F : Fin 2 → Fin 2 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  of fun x y =>
    Complex.I * ((F x.1 x.2 - F y.1 y.2 : ℝ) : ℂ) -
      ((C * ((if x.1 = y.1 then 0 else DA) + (if x.2 = y.2 then 0 else DB) +
        (F x.1 x.2 + F y.1 y.2 - F x.1 y.2 - F y.1 x.2)) : ℝ) : ℂ)

/-- The equal-weight product state: every entry is `1/4`. -/
noncomputable def rho0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  of fun _ _ => 1 / 4

/-- The witness vector `χ(a,b) = (1 + C²) ξ s_a + 2 C DA (C + i) s_b`. -/
noncomputable def witness (C DA : ℝ) (F : Fin 2 → Fin 2 → ℝ) : Fin 2 × Fin 2 → ℂ :=
  fun x => (((1 + C * C) * xi F * sgn x.1 : ℝ) : ℂ) +
    ((2 * C * DA * sgn x.2 : ℝ) : ℂ) * ((C : ℂ) + Complex.I)

/-- The first-order coefficient of the witness. -/
def coeff (C DA DB : ℝ) (F : Fin 2 → Fin 2 → ℝ) : ℝ :=
  2 * C * DA * (1 + C ^ 2) * (4 * C ^ 2 * DA * DB - (1 + C ^ 2) * xi F ^ 2)

/-- The generator is Hermitian: `Λ(y, x) = conj Λ(x, y)`. -/
theorem gen_conj (C DA DB : ℝ) (F : Fin 2 → Fin 2 → ℝ) (x y : Fin 2 × Fin 2) :
    gen C DA DB F y x = star (gen C DA DB F x y) := by
  apply Complex.ext
  · simp only [gen, of_apply, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re]
    simp only [eq_comm (a := y.1) (b := x.1), eq_comm (a := y.2) (b := x.2)]
    ring
  · simp [gen]

/-- The generator vanishes on the diagonal. -/
theorem gen_diag (C DA DB : ℝ) (F : Fin 2 → Fin 2 → ℝ) (x : Fin 2 × Fin 2) :
    gen C DA DB F x x = 0 := by
  simp [gen]

/-- The initial matrix is a Kronecker square of the one-body matrix with all entries `1/2`. -/
theorem rho0_eq_kronecker :
    rho0 = ((1 / 2 : ℝ) • vecMulVec (1 : Fin 2 → ℂ) (star 1)) ⊗ₖ
      ((1 / 2 : ℝ) • vecMulVec (1 : Fin 2 → ℂ) (star 1)) := by
  ext x y
  simp [rho0]
  norm_num

/-- The initial matrix is separable. -/
theorem rho0_isSeparable : IsSeparableMatrix rho0 := by
  have h : ((1 / 2 : ℝ) • vecMulVec (1 : Fin 2 → ℂ) (star 1)).PosSemidef :=
    (posSemidef_vecMulVec_self_star _).smul (by norm_num)
  rw [rho0_eq_kronecker]
  exact IsSeparableMatrix.kronecker h h

/-- The partial transpose of the initial matrix has zero expectation in the witness. -/
theorem quadForm_zero (C DA : ℝ) (F : Fin 2 → Fin 2 → ℝ) :
    star (witness C DA F) ⬝ᵥ (partialTranspose rho0 *ᵥ witness C DA F) = 0 := by
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, partialTranspose, rho0,
    witness, sgn]
  ring

/-- The first-order coefficient of the witness, computed. -/
theorem quadForm_first (C DA DB : ℝ) (F : Fin 2 → Fin 2 → ℝ) :
    star (witness C DA F) ⬝ᵥ
        (partialTranspose (rho0 ⊙ gen C DA DB F) *ᵥ witness C DA F) =
      ((coeff C DA DB F : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, partialTranspose,
      hadamard, rho0, gen, witness, sgn, xi]
    simp only [coeff, xi]
    ring
  · rw [Complex.ofReal_im]
    simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, partialTranspose,
      hadamard, rho0, gen, witness, sgn, xi]
    ring

/-- For `C > 0` and `DA > 0` the first-order coefficient is negative exactly when
`4 C² DA DB < (1 + C²) ξ²`. -/
theorem coeff_neg_iff {C DA : ℝ} (DB : ℝ) (F : Fin 2 → Fin 2 → ℝ) (hC : 0 < C) (hDA : 0 < DA) :
    coeff C DA DB F < 0 ↔ 4 * C ^ 2 * DA * DB < (1 + C ^ 2) * xi F ^ 2 := by
  have hpos : 0 < 2 * C * DA * (1 + C ^ 2) := by positivity
  unfold coeff
  constructor
  · intro h
    by_contra hc
    exact absurd h (not_lt.mpr (mul_nonneg hpos.le (sub_nonneg.mpr (not_lt.mp hc))))
  · intro h
    exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)

/-- The polynomial condition is the paper's two-branch condition: the canonical correlation
`s = |ξ| / (2 √(DA DB))` exceeds the threshold `C / √(1 + C²)`. -/
theorem entangling_iff_paper {C DA DB : ℝ} (F : Fin 2 → Fin 2 → ℝ) (hC : 0 < C) (hDA : 0 < DA)
    (hDB : 0 < DB) :
    4 * C ^ 2 * DA * DB < (1 + C ^ 2) * xi F ^ 2 ↔
      C / Real.sqrt (1 + C ^ 2) < |xi F| / (2 * Real.sqrt (DA * DB)) := by
  have h1 : 0 < Real.sqrt (1 + C ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < 2 * Real.sqrt (DA * DB) := by
    have := Real.sqrt_pos.mpr (mul_pos hDA hDB)
    positivity
  have key : (C * (2 * Real.sqrt (DA * DB))) ^ 2 < (|xi F| * Real.sqrt (1 + C ^ 2)) ^ 2 ↔
      C * (2 * Real.sqrt (DA * DB)) < |xi F| * Real.sqrt (1 + C ^ 2) :=
    pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero
  rw [div_lt_div_iff₀ h1 h2, ← key, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), sq_abs]
  constructor <;> intro h <;> nlinarith [h]

/-- **Two-branch entangling condition, first order.** For `C > 0`, `DA > 0` and
`4 C² DA DB < (1 + C²) ξ²`, the equal-weight product state evolved with the two-branch generator
is not separable for all `t` in some interval `(0, ε)`. -/
theorem exists_forall_not_isSeparableMatrix {C DA DB : ℝ} {F : Fin 2 → Fin 2 → ℝ} (hC : 0 < C)
    (hDA : 0 < DA) (h : 4 * C ^ 2 * DA * DB < (1 + C ^ 2) * xi F ^ 2) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → ¬ IsSeparableMatrix (evolve rho0 (gen C DA DB F) t) := by
  refine exists_forall_not_isSeparableMatrix_evolve (χ := witness C DA F) ?_ ?_
  · rw [quadForm_zero, Complex.zero_re]
  · rw [quadForm_first, Complex.ofReal_re]
    exact (coeff_neg_iff DB F hC hDA).mpr h

/-- The same with the condition in the paper's form, `C / √(1 + C²) < |ξ| / (2 √(DA DB))`. -/
theorem exists_forall_not_isSeparableMatrix_of_paper {C DA DB : ℝ} {F : Fin 2 → Fin 2 → ℝ}
    (hC : 0 < C) (hDA : 0 < DA) (hDB : 0 < DB)
    (h : C / Real.sqrt (1 + C ^ 2) < |xi F| / (2 * Real.sqrt (DA * DB))) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → ¬ IsSeparableMatrix (evolve rho0 (gen C DA DB F) t) :=
  exists_forall_not_isSeparableMatrix hC hDA ((entangling_iff_paper F hC hDA hDB).mpr h)

end TwoBranch

#print axioms TwoBranch.gen_conj
#print axioms TwoBranch.rho0_isSeparable
#print axioms TwoBranch.quadForm_zero
#print axioms TwoBranch.quadForm_first
#print axioms TwoBranch.coeff_neg_iff
#print axioms TwoBranch.entangling_iff_paper
#print axioms TwoBranch.exists_forall_not_isSeparableMatrix
#print axioms TwoBranch.exists_forall_not_isSeparableMatrix_of_paper
