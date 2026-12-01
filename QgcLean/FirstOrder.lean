import QgcLean.Separable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The first-order lemma: a negative first-order coefficient rules out separability

A matrix `ρ` that evolves entrywise, `ρ_t i j = ρ i j * exp (t * Λ i j)` (`Matrix.evolve`), has
quadratic forms `t ↦ star χ ⬝ᵥ (ρ_t *ᵥ χ)` that are finite sums of exponentials in `t`.

Proved here, in plain words (`ι`, `m`, `n` finite index types, all matrices complex):

* the quadratic form of the evolved matrix is differentiable at `t = 0`, and its derivative is
  the quadratic form of the entrywise product `ρ ⊙ Λ` (`hasDerivAt_quadForm_evolve`);
* a real function that vanishes at `0` and has a negative derivative there is negative on an
  interval `(0, ε)` (`exists_forall_neg_of_hasDerivAt_neg`);
* hence, if for some vector `χ` the real part of the quadratic form of `ρ` vanishes and the
  real part of the quadratic form of `ρ ⊙ Λ` is negative, the evolved matrix is not positive
  semidefinite for all `t` in some interval `(0, ε)`
  (`exists_forall_not_posSemidef_evolve`);
* the partial transpose commutes with the entrywise evolution and with the entrywise product
  (`partialTranspose_evolve`, `partialTranspose_hadamard`), so the same statement holds for the
  partial transpose of the evolved matrix, and by the Peres direction the evolved matrix is
  then not separable for all `t` in `(0, ε)`
  (`exists_forall_not_isSeparableMatrix_evolve`).

Nothing is assumed about `ρ` and `Λ` beyond the two conditions on the vector `χ`: no
Hermiticity, no positivity, no normalisation, no zero diagonal of `Λ`. In the physics `ρ` is a
density matrix and `Λ` is Hermitian with zero diagonal, but the lemma does not use it.
-/

open scoped ComplexOrder Topology
open Matrix Filter

namespace Matrix

variable {ι : Type*}

/-- Entrywise evolution: the entry `ρ i j` is multiplied by `exp (t * Λ i j)`. -/
noncomputable def evolve (ρ Λ : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  of fun i j => ρ i j * Complex.exp (t * Λ i j)

@[simp]
theorem evolve_apply (ρ Λ : Matrix ι ι ℂ) (t : ℝ) (i j : ι) :
    evolve ρ Λ t i j = ρ i j * Complex.exp (t * Λ i j) :=
  rfl

/-- At time zero nothing has happened. -/
@[simp]
theorem evolve_zero (ρ Λ : Matrix ι ι ℂ) : evolve ρ Λ 0 = ρ := by
  ext i j
  simp

/-- A real function that vanishes at `0` and has a negative derivative there is negative on an
interval `(0, ε)`. -/
theorem exists_forall_neg_of_hasDerivAt_neg {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0)
    (h0 : g 0 = 0) (hneg : g' < 0) : ∃ ε > 0, ∀ t, 0 < t → t < ε → g t < 0 := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 :=
    hg.tendsto_slope_zero_right.eventually (eventually_lt_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, H⟩ := hev
  refine ⟨ε, hε, fun t ht htε => ?_⟩
  have h := H (y := t) (by simpa [abs_of_pos ht] using htε) ht
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at h
  by_contra hc
  exact absurd h (not_lt.mpr (mul_nonneg (inv_pos.mpr ht).le (not_lt.mp hc)))

variable [Fintype ι]

/-- **First-order expansion.** The quadratic form of the entrywise-evolved matrix has, at
`t = 0`, the derivative given by the quadratic form of the entrywise product `ρ ⊙ Λ`. -/
theorem hasDerivAt_quadForm_evolve (ρ Λ : Matrix ι ι ℂ) (χ : ι → ℂ) :
    HasDerivAt (fun t : ℝ => star χ ⬝ᵥ (evolve ρ Λ t *ᵥ χ)) (star χ ⬝ᵥ ((ρ ⊙ Λ) *ᵥ χ)) 0 := by
  have hexp : ∀ c : ℂ, HasDerivAt (fun t : ℝ => Complex.exp (t * c)) c 0 := by
    intro c
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * c) c 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c
    simpa using h1.cexp
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  have h := (((hexp (Λ i j)).const_mul (ρ i j)).mul_const (χ j)).const_mul (star χ i)
  simpa [hadamard_apply] using h

/-- **First-order lemma.** If the real part of the quadratic form of `ρ` at `χ` vanishes and the
real part of the quadratic form of `ρ ⊙ Λ` at `χ` is negative, then the entrywise-evolved matrix
is not positive semidefinite for all `t` in some interval `(0, ε)`. No other hypothesis on `ρ`,
`Λ` or `χ`. -/
theorem exists_forall_not_posSemidef_evolve {ρ Λ : Matrix ι ι ℂ} {χ : ι → ℂ}
    (h0 : (star χ ⬝ᵥ (ρ *ᵥ χ)).re = 0) (h1 : (star χ ⬝ᵥ ((ρ ⊙ Λ) *ᵥ χ)).re < 0) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → ¬ (evolve ρ Λ t).PosSemidef := by
  have hg : HasDerivAt (fun t : ℝ => (star χ ⬝ᵥ (evolve ρ Λ t *ᵥ χ)).re)
      (star χ ⬝ᵥ ((ρ ⊙ Λ) *ᵥ χ)).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_quadForm_evolve ρ Λ χ)
  obtain ⟨ε, hε, H⟩ := exists_forall_neg_of_hasDerivAt_neg hg (by simpa using h0) h1
  refine ⟨ε, hε, fun t ht htε hpos => ?_⟩
  have hnn : 0 ≤ (star χ ⬝ᵥ (evolve ρ Λ t *ᵥ χ)).re :=
    (Complex.nonneg_iff.mp (hpos.dotProduct_mulVec_nonneg χ)).1
  exact absurd (H t ht htε) (not_lt.mpr hnn)

section Bipartite

variable {m n : Type*}

/-- The partial transpose commutes with the entrywise evolution. -/
theorem partialTranspose_evolve (ρ Λ : Matrix (m × n) (m × n) ℂ) (t : ℝ) :
    partialTranspose (evolve ρ Λ t) = evolve (partialTranspose ρ) (partialTranspose Λ) t :=
  rfl

/-- The partial transpose commutes with the entrywise product. -/
theorem partialTranspose_hadamard (ρ Λ : Matrix (m × n) (m × n) ℂ) :
    partialTranspose (ρ ⊙ Λ) = partialTranspose ρ ⊙ partialTranspose Λ :=
  rfl

variable [Fintype m] [Fintype n]

/-- First-order lemma for the partial transpose: under the two conditions on `χ`, the partial
transpose of the evolved matrix is not positive semidefinite for all `t` in some `(0, ε)`. -/
theorem exists_forall_not_posSemidef_partialTranspose_evolve
    {ρ Λ : Matrix (m × n) (m × n) ℂ} {χ : m × n → ℂ}
    (h0 : (star χ ⬝ᵥ (partialTranspose ρ *ᵥ χ)).re = 0)
    (h1 : (star χ ⬝ᵥ (partialTranspose (ρ ⊙ Λ) *ᵥ χ)).re < 0) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → ¬ (partialTranspose (evolve ρ Λ t)).PosSemidef := by
  simp only [partialTranspose_evolve]
  exact exists_forall_not_posSemidef_evolve h0 (by rwa [← partialTranspose_hadamard])

variable [DecidableEq m] [DecidableEq n]

/-- **A negative first-order coefficient entangles.** Let `ρ`, `Λ` be complex matrices indexed
by `m × n` and `χ` a vector with

* `re (star χ ⬝ᵥ (partialTranspose ρ *ᵥ χ)) = 0` (the partial transpose of the initial matrix
  has zero expectation in `χ`), and
* `re (star χ ⬝ᵥ (partialTranspose (ρ ⊙ Λ) *ᵥ χ)) < 0` (the first-order coefficient is
  negative).

Then there is `ε > 0` such that for every `t` in `(0, ε)` the evolved matrix
`ρ i j * exp (t * Λ i j)` is not separable. Nothing else is assumed about `ρ`, `Λ`, `χ`. -/
theorem exists_forall_not_isSeparableMatrix_evolve
    {ρ Λ : Matrix (m × n) (m × n) ℂ} {χ : m × n → ℂ}
    (h0 : (star χ ⬝ᵥ (partialTranspose ρ *ᵥ χ)).re = 0)
    (h1 : (star χ ⬝ᵥ (partialTranspose (ρ ⊙ Λ) *ᵥ χ)).re < 0) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → ¬ IsSeparableMatrix (evolve ρ Λ t) := by
  obtain ⟨ε, hε, H⟩ := exists_forall_not_posSemidef_partialTranspose_evolve h0 h1
  exact ⟨ε, hε, fun t ht htε =>
    not_isSeparableMatrix_of_not_posSemidef_partialTranspose (H t ht htε)⟩

end Bipartite

end Matrix

#print axioms Matrix.hasDerivAt_quadForm_evolve
#print axioms Matrix.exists_forall_neg_of_hasDerivAt_neg
#print axioms Matrix.exists_forall_not_posSemidef_evolve
#print axioms Matrix.exists_forall_not_posSemidef_partialTranspose_evolve
#print axioms Matrix.exists_forall_not_isSeparableMatrix_evolve
