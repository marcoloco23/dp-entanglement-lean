import QgcLean.SeparableClosed

/-!
# Product states with complex amplitudes

`GeneralBranchEntangle` proves the entangling direction for a product state with real non-zero
amplitudes. Here the amplitudes `ψ a`, `φ b` are complex and non-zero.

The reduction. Entrywise multiplication by the matrix
`D(ab, a'b') = u a · conj (u a') · v b · conj (v b')`, with `u a = conj (ψ a) / |ψ a|` and
`v b = conj (φ b) / |φ b|` (conjugation by a local diagonal unitary), turns the product state
with amplitudes `ψ`, `φ` into the one with amplitudes `|ψ|`, `|φ|`. It commutes with the
entrywise evolution, `D` is separable, and so is its partial transpose. Hence it preserves
separability and positivity of the partial transpose, and the real-amplitude theorems apply.

Proved here, in plain words (`m`, `n`, `κ` finite, any generator `Λ`, any real `t`):

* the evolved state with amplitudes `|ψ|`, `|φ|` is `D ⊙` the evolved state with amplitudes
  `ψ`, `φ` (`exists_phase_evolve_eq`), so separability and a positive semidefinite partial
  transpose pass from the complex-amplitude state to the real-amplitude one
  (`isSeparableMatrix_evolve_norm`, `partialTranspose_posSemidef_evolve_norm`);
* above threshold (one mode with `C² < s i₀ ² (1 + C²)`, `C > 0`, dual vectors for that mode):
  for complex non-zero amplitudes the partial transpose of the evolved product state is not
  positive semidefinite, and the state is not separable, for all `t` in some `(0, ε)`
  (`exists_forall_not_posSemidef_partialTranspose_complex`,
  `exists_forall_not_isSeparableMatrix_complex`);
* both directions (`isSeparableMatrix_forall_iff_complex`): if `C > 0` and every mode with
  `s i ≠ 0` has dual vectors, the evolved product state with complex non-zero amplitudes is
  separable at all `t ≥ 0` if and only if `s i ² (1 + C²) ≤ C²` for every `i`. Dual vectors are
  required only for modes with `s i ≠ 0`, which is weaker than in
  `SeparableBelow.isSeparableMatrix_forall_iff`.

Assumed: the generator in canonical coordinates and the dual vectors, as before
(`CanonicalCoordinates` supplies both for the paper's generator).

Not proved here: initial states that are not product states are not treated above threshold.
-/

set_option linter.unusedSectionVars false

open scoped ComplexOrder Kronecker
open Matrix

namespace GeneralBranch

variable {m n κ : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The product state `(ψ ψ†) ⊗ₖ (φ φ†)` with complex amplitudes. -/
noncomputable def prodStateC (ψ : m → ℂ) (φ : n → ℂ) : Matrix (m × n) (m × n) ℂ :=
  vecMulVec ψ (star ψ) ⊗ₖ vecMulVec φ (star φ)

/-- The product state with complex amplitudes is separable. -/
theorem prodStateC_isSeparable (ψ : m → ℂ) (φ : n → ℂ) : IsSeparableMatrix (prodStateC ψ φ) :=
  IsSeparableMatrix.kronecker (posSemidef_vecMulVec_self_star _)
    (posSemidef_vecMulVec_self_star _)

/-- For real amplitudes `prodStateC` is `prodState`. -/
theorem prodStateC_ofReal (ψ : m → ℝ) (φ : n → ℝ) :
    prodStateC (fun a => (ψ a : ℂ)) (fun b => (φ b : ℂ)) = prodState ψ φ := rfl

/-- A unit phase that rotates a non-zero complex number onto its absolute value. -/
theorem exists_phase {ι : Type*} {ψ : ι → ℂ} (hψ : ∀ a, ψ a ≠ 0) :
    ∃ u : ι → ℂ, (∀ a, u a * ψ a = ((‖ψ a‖ : ℝ) : ℂ)) ∧
      ∀ a, star (u a) * star (ψ a) = ((‖ψ a‖ : ℝ) : ℂ) := by
  have h1 : ∀ a, (starRingEnd ℂ) (ψ a) / ((‖ψ a‖ : ℝ) : ℂ) * ψ a = ((‖ψ a‖ : ℝ) : ℂ) := fun a => by
    have hn : ((‖ψ a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hψ a)
    rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn, pow_two]
  refine ⟨fun a => (starRingEnd ℂ) (ψ a) / ((‖ψ a‖ : ℝ) : ℂ), h1, fun a => ?_⟩
  rw [← star_mul', h1, Complex.star_def, Complex.conj_ofReal]

/-- **Removing the phases.** There is a matrix `D` of local rank-one form, separable, such that
for every generator `Λ` and time `t` the evolved state with amplitudes `|ψ|`, `|φ|` is `D ⊙` the
evolved state with amplitudes `ψ`, `φ`. -/
theorem exists_phase_evolve_eq {ψ : m → ℂ} {φ : n → ℂ} (hψ : ∀ a, ψ a ≠ 0)
    (hφ : ∀ b, φ b ≠ 0) :
    ∃ D : Matrix (m × n) (m × n) ℂ, IsSeparableMatrix D ∧
      ∀ (Λ : Matrix (m × n) (m × n) ℂ) (t : ℝ),
        evolve (prodState (fun a => ‖ψ a‖) fun b => ‖φ b‖) Λ t =
          D ⊙ evolve (prodStateC ψ φ) Λ t := by
  obtain ⟨u, hu1, hu2⟩ := exists_phase hψ
  obtain ⟨v, hv1, hv2⟩ := exists_phase hφ
  refine ⟨_, IsSeparableMatrix.rankOne u v, fun Λ t => ?_⟩
  ext x y
  have e : ((‖ψ x.1‖ : ℝ) : ℂ) * ((‖ψ y.1‖ : ℝ) : ℂ) *
      (((‖φ x.2‖ : ℝ) : ℂ) * ((‖φ y.2‖ : ℝ) : ℂ)) =
      u x.1 * star (u y.1) * (v x.2 * star (v y.2)) *
        (ψ x.1 * star (ψ y.1) * (φ x.2 * star (φ y.2))) := by
    rw [← hu1 x.1, ← hu2 y.1, ← hv1 x.2, ← hv2 y.2]
    ring
  simp only [evolve_apply, hadamard_apply, prodState, prodStateC, kroneckerMap_apply,
    vecMulVec_apply, Pi.star_apply, of_apply, Complex.star_def, Complex.conj_ofReal]
  simp only [Complex.star_def] at e
  rw [e]
  ring

/-- If the evolved state with complex amplitudes is separable, so is the one with their absolute
values as amplitudes. -/
theorem isSeparableMatrix_evolve_norm {ψ : m → ℂ} {φ : n → ℂ} (hψ : ∀ a, ψ a ≠ 0)
    (hφ : ∀ b, φ b ≠ 0) {Λ : Matrix (m × n) (m × n) ℂ} {t : ℝ}
    (h : IsSeparableMatrix (evolve (prodStateC ψ φ) Λ t)) :
    IsSeparableMatrix (evolve (prodState (fun a => ‖ψ a‖) fun b => ‖φ b‖) Λ t) := by
  obtain ⟨D, hD, hDe⟩ := exists_phase_evolve_eq hψ hφ
  rw [hDe]
  exact hD.hadamard h

/-- If the evolved state with complex amplitudes has a positive semidefinite partial transpose,
so does the one with their absolute values as amplitudes. -/
theorem partialTranspose_posSemidef_evolve_norm {ψ : m → ℂ} {φ : n → ℂ} (hψ : ∀ a, ψ a ≠ 0)
    (hφ : ∀ b, φ b ≠ 0) {Λ : Matrix (m × n) (m × n) ℂ} {t : ℝ}
    (h : (partialTranspose (evolve (prodStateC ψ φ) Λ t)).PosSemidef) :
    (partialTranspose (evolve (prodState (fun a => ‖ψ a‖) fun b => ‖φ b‖) Λ t)).PosSemidef := by
  obtain ⟨D, hD, hDe⟩ := exists_phase_evolve_eq hψ hφ
  rw [hDe, partialTranspose_hadamard]
  exact hD.partialTranspose_posSemidef.hadamard h

variable [Fintype κ] [DecidableEq κ] {C : ℝ} {s : κ → ℝ} {x : κ → m → ℝ} {y : κ → n → ℝ}

/-- **Above threshold, complex amplitudes: the partial transpose turns negative.** -/
theorem exists_forall_not_posSemidef_partialTranspose_complex {i₀ : κ} {q : m → ℝ} {r : n → ℝ}
    (φA : m → ℝ) (φB : n → ℝ) (hC : 0 < C) (hs : C ^ 2 < s i₀ ^ 2 * (1 + C ^ 2))
    (hq0 : ∑ a, q a = 0) (hr0 : ∑ b, r b = 0)
    (hq : ∀ i, ∑ a, q a * x i a = if i = i₀ then 1 else 0)
    (hr : ∀ i, ∑ b, r b * y i b = if i = i₀ then 1 else 0) {ψ : m → ℂ} {φ : n → ℂ}
    (hψ : ∀ a, ψ a ≠ 0) (hφ : ∀ b, φ b ≠ 0) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε →
      ¬ (partialTranspose (evolve (prodStateC ψ φ) (gen C s x y φA φB) t)).PosSemidef := by
  obtain ⟨ε, hε, H⟩ := exists_forall_not_posSemidef_partialTranspose φA φB hC hs hq0 hr0 hq hr
    (ψ := fun a => ‖ψ a‖) (φ := fun b => ‖φ b‖) (fun a => norm_ne_zero_iff.mpr (hψ a))
    (fun b => norm_ne_zero_iff.mpr (hφ b))
  exact ⟨ε, hε, fun t ht htε h => H t ht htε (partialTranspose_posSemidef_evolve_norm hψ hφ h)⟩

/-- **Above threshold, complex amplitudes: not separable at small times.** If one mode `i₀` has
`C² < s i₀ ² (1 + C²)` and dual vectors `q`, `r` isolate it, every product state with complex
non-zero amplitudes evolves into a matrix that is not separable for all `t` in some
`(0, ε)`. -/
theorem exists_forall_not_isSeparableMatrix_complex {i₀ : κ} {q : m → ℝ} {r : n → ℝ}
    (φA : m → ℝ) (φB : n → ℝ) (hC : 0 < C) (hs : C ^ 2 < s i₀ ^ 2 * (1 + C ^ 2))
    (hq0 : ∑ a, q a = 0) (hr0 : ∑ b, r b = 0)
    (hq : ∀ i, ∑ a, q a * x i a = if i = i₀ then 1 else 0)
    (hr : ∀ i, ∑ b, r b * y i b = if i = i₀ then 1 else 0) {ψ : m → ℂ} {φ : n → ℂ}
    (hψ : ∀ a, ψ a ≠ 0) (hφ : ∀ b, φ b ≠ 0) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε →
      ¬ IsSeparableMatrix (evolve (prodStateC ψ φ) (gen C s x y φA φB) t) := by
  obtain ⟨ε, hε, H⟩ :=
    exists_forall_not_posSemidef_partialTranspose_complex φA φB hC hs hq0 hr0 hq hr hψ hφ
  exact ⟨ε, hε, fun t ht htε =>
    not_isSeparableMatrix_of_not_posSemidef_partialTranspose (H t ht htε)⟩

/-- **Both directions, complex amplitudes.** Suppose `C > 0` and every mode with `s i ≠ 0` has
dual vectors. A product state with complex non-zero amplitudes is separable at all times
`t ≥ 0` exactly when every mode is at or below threshold. -/
theorem isSeparableMatrix_forall_iff_complex (φA : m → ℝ) (φB : n → ℝ) (hC : 0 < C)
    (hdual : ∀ i₀, s i₀ ≠ 0 → ∃ (q : m → ℝ) (r : n → ℝ), ∑ a, q a = 0 ∧ ∑ b, r b = 0 ∧
      (∀ i, ∑ a, q a * x i a = if i = i₀ then 1 else 0) ∧
      (∀ i, ∑ b, r b * y i b = if i = i₀ then 1 else 0))
    {ψ : m → ℂ} {φ : n → ℂ} (hψ : ∀ a, ψ a ≠ 0) (hφ : ∀ b, φ b ≠ 0) :
    (∀ t : ℝ, 0 ≤ t → IsSeparableMatrix (evolve (prodStateC ψ φ) (gen C s x y φA φB) t)) ↔
      ∀ i, s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2 := by
  constructor
  · intro h i₀
    by_contra hc
    have hs0 : s i₀ ≠ 0 := by
      rintro h0
      rw [h0] at hc
      exact hc (by nlinarith [sq_nonneg C])
    obtain ⟨q, r, hq0, hr0, hq, hr⟩ := hdual i₀ hs0
    obtain ⟨ε, hε, H⟩ := exists_forall_not_isSeparableMatrix_complex φA φB hC
      (not_le.mp hc) hq0 hr0 hq hr hψ hφ
    exact H (ε / 2) (by positivity) (by linarith) (h (ε / 2) (by positivity))
  · intro h t ht
    exact SeparableBelow.general_evolve_isSeparable x y φA φB hC.le h ht
      (prodStateC_isSeparable ψ φ)

end GeneralBranch

#print axioms GeneralBranch.exists_phase_evolve_eq
#print axioms GeneralBranch.isSeparableMatrix_evolve_norm
#print axioms GeneralBranch.exists_forall_not_posSemidef_partialTranspose_complex
#print axioms GeneralBranch.exists_forall_not_isSeparableMatrix_complex
#print axioms GeneralBranch.isSeparableMatrix_forall_iff_complex
