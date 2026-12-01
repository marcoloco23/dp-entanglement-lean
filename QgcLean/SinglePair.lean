import QgcLean.FirstOrder
import QgcLean.HadamardEvolution
-- Not used below: imported only so that lake builds this file after `TwoBranch`, not beside
-- it. Built side by side the two need close to 6 GB of memory.
import QgcLean.TwoBranch

/-!
# One canonical pair below threshold: the positive partial transpose is preserved

The decomposed single-pair form of the generator is taken here as given (the decomposition of
the paper's generator into such pairs is not formalised). Each branch `a` of the first body
carries a real coordinate `u a`, each branch `b` of the second a real coordinate `v b`, and

  `Λ(ab, a'b') = i ω (u v - u' v') - ½ (γA (u - u')² + γB (v - v')² + 2 c (u - u') (v - v'))`

with `u = u a`, `u' = u a'`, `v = v b`, `v' = v b'`. The paper's pair generator
(`criterion.tex`, Eq. (pairs)) is the case `γA = γB = C`, `c = C s`, `ω = s`, with `s` the
singular value of the pair.

Proved here, in plain words (`m`, `n` finite, `t ≥ 0`):

* a Hermitian form in two real coordinates, `γA U U' + z U V' + conj z V U' + γB V V'`, is a
  positive semidefinite kernel when `γA, γB ≥ 0` and `|z|² ≤ γA γB` (`posSemidef_form`);
* for `γA, γB ≥ 0` and `c² ≤ γA γB` the multiplier matrix `exp (t Λ)` is positive
  semidefinite (`multiplier_posSemidef`), so the evolution maps positive semidefinite matrices
  to positive semidefinite matrices (`evolve_posSemidef`);
* for `γA, γB ≥ 0` and `c² + ω² ≤ γA γB` the partial transpose of the multiplier matrix is
  positive semidefinite (`partialTranspose_multiplier_posSemidef`), so the evolution maps
  matrices with a positive semidefinite partial transpose to matrices with a positive
  semidefinite partial transpose (`partialTranspose_evolve_posSemidef`);
* in the paper's parameters the second condition reads `s² (1 + C²) ≤ C²`, the square of the
  paper's `s √(1 + C²) ≤ C` (`ppt_preserved_paper`).

This is "a positive partial transpose is preserved below threshold". It is weaker than the
paper's statement that the evolution is a separable operation: a positive partial transpose
does not imply separability beyond dimensions `2 × 2` and `2 × 3`. The paper's Gaussian-average
representation is not formalised; `SeparableBelow` proves by another construction that below
threshold the evolved matrix is a limit of separable matrices.
-/

open scoped ComplexOrder
open Matrix

namespace SinglePair

variable {ι m n : Type*}

/-- The single-pair generator. -/
noncomputable def gen (gA gB c ω : ℝ) (u : m → ℝ) (v : n → ℝ) : Matrix (m × n) (m × n) ℂ :=
  of fun x y =>
    Complex.I * ((ω * (u x.1 * v x.2 - u y.1 * v y.2) : ℝ) : ℂ) -
      (((gA * (u x.1 - u y.1) ^ 2 + gB * (v x.2 - v y.2) ^ 2 +
        2 * c * (u x.1 - u y.1) * (v x.2 - v y.2)) / 2 : ℝ) : ℂ)

/-- The Hermitian form `γA U U' + z U V' + conj z V U' + γB V V'` as a kernel on `ι`. -/
def form (gA gB : ℝ) (z : ℂ) (U V : ι → ℝ) : Matrix ι ι ℂ :=
  of fun x y => ((gA * U x * U y : ℝ) : ℂ) + z * ((U x * V y : ℝ) : ℂ) +
    star z * ((V x * U y : ℝ) : ℂ) + ((gB * V x * V y : ℝ) : ℂ)

/-- The Hermitian form is a positive semidefinite kernel when `γA, γB ≥ 0` and
`|z|² ≤ γA γB`. -/
theorem posSemidef_form [Finite ι] (U V : ι → ℝ) {gA gB : ℝ} {z : ℂ} (hA : 0 ≤ gA)
    (hB : 0 ≤ gB) (hz : Complex.normSq z ≤ gA * gB) : (form gA gB z U V).PosSemidef := by
  have hV : (vecMulVec (fun x => (V x : ℂ)) (star fun x => (V x : ℂ))).PosSemidef :=
    posSemidef_vecMulVec_self_star _
  rcases hA.eq_or_lt with h0 | hpos
  · have hz0 : z = 0 := by
      apply Complex.normSq_eq_zero.mp
      have := Complex.normSq_nonneg z
      rw [← h0, zero_mul] at hz
      linarith
    subst hz0 h0
    convert hV.smul hB using 1
    ext x y
    simp [form, vecMulVec_apply, mul_assoc]
  · have hk : 0 ≤ gB - Complex.normSq z / gA := by
      rw [sub_nonneg, div_le_iff₀ hpos]
      linarith
    have hne : (gA : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    convert ((posSemidef_vecMulVec_self_star
      (fun x => (U x : ℂ) + star z / gA * (V x : ℂ))).smul hpos.le).add (hV.smul hk) using 1
    ext x y
    simp only [form, of_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.star_apply, Complex.real_smul]
    push_cast
    rw [← Complex.mul_conj]
    simp only [Complex.star_def, map_add, map_mul, map_div₀, Complex.conj_conj,
      Complex.conj_ofReal]
    field_simp
    ring

/-- A kernel `φ x * conj (φ y) * exp (t * H x y)` with `H` positive semidefinite and `t ≥ 0` is
positive semidefinite. -/
theorem posSemidef_exp_kernel [Fintype ι] (φ : ι → ℂ) {H : Matrix ι ι ℂ} (hH : H.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    (of fun x y => φ x * star (φ y) * Complex.exp (t * H x y) : Matrix ι ι ℂ).PosSemidef := by
  convert (posSemidef_vecMulVec_self_star φ).hadamard (hH.smul ht).entrywise_complex_exp using 1
  ext x y
  simp [vecMulVec_apply]

variable [Fintype m] [Fintype n]

/-- The multiplier matrix `exp (t Λ)` is positive semidefinite for `γA, γB ≥ 0`,
`c² ≤ γA γB`, `t ≥ 0`. -/
theorem multiplier_posSemidef {gA gB c : ℝ} (ω : ℝ) (u : m → ℝ) (v : n → ℝ) (hA : 0 ≤ gA)
    (hB : 0 ≤ gB) (hc : c ^ 2 ≤ gA * gB) {t : ℝ} (ht : 0 ≤ t) :
    (of fun x y => Complex.exp (t * gen gA gB c ω u v x y)).PosSemidef := by
  have hH : (form gA gB (c : ℝ) (fun x : m × n => u x.1) (fun x => v x.2)).PosSemidef :=
    posSemidef_form _ _ hA hB (by simpa [Complex.normSq_apply, ← sq] using hc)
  convert posSemidef_exp_kernel (fun x : m × n => Complex.exp (t * (Complex.I *
    ((ω * (u x.1 * v x.2) : ℝ) : ℂ) - (((gA * u x.1 ^ 2 + gB * v x.2 ^ 2 +
      2 * c * u x.1 * v x.2) / 2 : ℝ) : ℂ)))) hH ht using 1
  ext x y
  simp only [of_apply, gen, form, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The partial transpose of the multiplier matrix `exp (t Λ)` is positive semidefinite for
`γA, γB ≥ 0`, `c² + ω² ≤ γA γB`, `t ≥ 0`. -/
theorem partialTranspose_multiplier_posSemidef {gA gB c ω : ℝ} (u : m → ℝ) (v : n → ℝ)
    (hA : 0 ≤ gA) (hB : 0 ≤ gB) (hc : c ^ 2 + ω ^ 2 ≤ gA * gB) {t : ℝ} (ht : 0 ≤ t) :
    (partialTranspose (of fun x y => Complex.exp (t * gen gA gB c ω u v x y))).PosSemidef := by
  have hH : (form gA gB (-(c : ℂ) + Complex.I * ω) (fun x : m × n => u x.1)
      (fun x => v x.2)).PosSemidef :=
    posSemidef_form _ _ hA hB (by simpa [Complex.normSq_apply, ← sq] using hc)
  convert posSemidef_exp_kernel (fun x : m × n => Complex.exp (t *
    (-((gA * u x.1 ^ 2 + gB * v x.2 ^ 2 - 2 * c * u x.1 * v x.2) / 2 : ℝ) : ℂ))) hH ht using 1
  ext x y
  simp only [partialTranspose, of_apply, gen, form, Complex.star_def, ← Complex.exp_conj,
    ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Below the weaker threshold the evolution keeps positive semidefinite matrices positive
semidefinite. -/
theorem evolve_posSemidef {gA gB c : ℝ} (ω : ℝ) (u : m → ℝ) (v : n → ℝ) (hA : 0 ≤ gA)
    (hB : 0 ≤ gB) (hc : c ^ 2 ≤ gA * gB) {t : ℝ} (ht : 0 ≤ t)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) :
    (evolve ρ (gen gA gB c ω u v) t).PosSemidef :=
  hρ.hadamard (multiplier_posSemidef ω u v hA hB hc ht)

/-- **Positive partial transpose is preserved below threshold.** For `γA, γB ≥ 0`,
`c² + ω² ≤ γA γB` and `t ≥ 0`, a matrix with a positive semidefinite partial transpose evolves
into one with a positive semidefinite partial transpose. -/
theorem partialTranspose_evolve_posSemidef {gA gB c ω : ℝ} (u : m → ℝ) (v : n → ℝ)
    (hA : 0 ≤ gA) (hB : 0 ≤ gB) (hc : c ^ 2 + ω ^ 2 ≤ gA * gB) {t : ℝ} (ht : 0 ≤ t)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : (partialTranspose ρ).PosSemidef) :
    (partialTranspose (evolve ρ (gen gA gB c ω u v) t)).PosSemidef :=
  hρ.hadamard (partialTranspose_multiplier_posSemidef u v hA hB hc ht)

/-- The paper's pair generator, `γA = γB = C`, `c = C s`, `ω = s`: for `C ≥ 0`,
`s² (1 + C²) ≤ C²` and `t ≥ 0`, a positive semidefinite matrix with a positive semidefinite
partial transpose evolves into one. -/
theorem ppt_preserved_paper {C s : ℝ} (u : m → ℝ) (v : n → ℝ) (hC : 0 ≤ C)
    (hs : s ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ} (ht : 0 ≤ t)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef)
    (hρT : (partialTranspose ρ).PosSemidef) :
    (evolve ρ (gen C C (C * s) s u v) t).PosSemidef ∧
      (partialTranspose (evolve ρ (gen C C (C * s) s u v) t)).PosSemidef := by
  have h2 : (C * s) ^ 2 + s ^ 2 ≤ C * C := by nlinarith
  have h1 : (C * s) ^ 2 ≤ C * C := le_trans (le_add_of_nonneg_right (sq_nonneg s)) h2
  exact ⟨evolve_posSemidef s u v hC hC h1 ht hρ,
    partialTranspose_evolve_posSemidef u v hC hC h2 ht hρT⟩

end SinglePair

#print axioms SinglePair.posSemidef_form
#print axioms SinglePair.multiplier_posSemidef
#print axioms SinglePair.partialTranspose_multiplier_posSemidef
#print axioms SinglePair.evolve_posSemidef
#print axioms SinglePair.partialTranspose_evolve_posSemidef
#print axioms SinglePair.ppt_preserved_paper
