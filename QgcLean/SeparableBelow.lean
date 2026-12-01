import QgcLean.SeparableLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Below threshold the evolution is a limit of separable matrices

The generator is taken in canonical coordinates, as in `SinglePair` and `GeneralBranch` (that
the paper's generator has this form is proved later, in `CanonicalCoordinates`). For one pair with real coordinates
`u a`, `v b`, noise strength `C ≥ 0` and singular value `s`,

  `Λ(ab, a'b') = i s (u v − u' v') − (C/2)(u − u')² − (C/2)(v − v')² − C s (u − u')(v − v')`.

The paper obtains separability below threshold from a Gaussian average. Here the Gaussian
average is replaced by an elementary construction with four outcomes and a limit.

Proved here, in plain words (`m`, `n`, `κ` finite, `t ≥ 0`):

* with `r ≥ 0`, `r² = 1 + C²`, a real `η`, and the four pairs of complex numbers
  `(c, d) = (±c₊, ±c₊), (±c₋, ∓c₋)`, `c± = η (1 + i (C ± r))`, the matrix
  `M(ab, a'b') = ¼ ∑ (1 + c u)(1 + conj c · u')(1 + d v)(1 + conj d · v')` (`mixture`) is
  separable (`mixture_isSeparable`) and equals, entry by entry,
  `1 + η² · 2r · q + η⁴ · ρ · u u' v v'` with
  `q = r u u' + r v v' + (i − C) u v + (−i − C) u' v' + C u v' + C u' v` (`mixture_apply`);
* the generator splits as `Λ = s q + (C − s r)(u u' + v v') − (C/2)(u² + u'² + v² + v'²)`
  (`gen_split`), for any `r`;
* the entrywise `N`-th powers of `M` at `η² = t s / (2 r N)` converge entry by entry to
  `exp (t s q)`, so the matrix `exp (t s q)` is a limit of separable matrices
  (`expQ_isSeparableLimit`); this needs `s ≥ 0` and no threshold condition;
* for `C ≥ 0` and `s² (1 + C²) ≤ C²` the remaining factor
  `exp (t (C − s r) u u') · exp (t (C − s r) v v')` times the local diagonal factors is a
  Kronecker product of two positive semidefinite matrices (`localFactor_posSemidef`), hence
  the multiplier `exp (t Λ)` is a limit of separable matrices
  (`pair_multiplier_isSeparableLimit`), and the evolution maps limits of separable matrices,
  in particular separable matrices, to limits of separable matrices
  (`pair_evolve_isSeparableLimit`, `pair_evolve_isSeparableLimit_of_separable`);
* the same for any finite set of modes with local phases, `GeneralBranch.gen`, when every mode
  satisfies `s i ² (1 + C²) ≤ C²` (`general_multiplier_isSeparableLimit`,
  `general_evolve_isSeparableLimit`, `general_evolve_isSeparableLimit_of_separable`);
* control, above threshold: if one mode has `C² < s i₀ ² (1 + C²)` (with the dual vectors of
  `GeneralBranchEntangle`), a product state with real non-zero amplitudes is not a limit of
  separable matrices for all `t` in some `(0, ε)` (`exists_forall_not_isSeparableLimit`);
* both directions together: if every mode has dual vectors and `C > 0`, the evolved product
  state is a limit of separable matrices at all `t ≥ 0` if and only if `s i ² (1 + C²) ≤ C²`
  for every `i` (`isSeparableLimit_forall_iff`).

Where the threshold is used. Only in `pair_multiplier_isSeparableLimit_of_nonneg`: the
hypothesis `s² (1 + C²) ≤ C²` gives `0 ≤ C − s r`, which is what makes the kernel
`(C − s r) u u'` positive semidefinite in `localFactor_posSemidef`. Above threshold that
coefficient is negative and the construction stops there; `exists_forall_not_isSeparableLimit`
shows that no other construction can succeed.

Not proved in this file: that the set of separable matrices is closed. `SeparableClosed` proves
it and restates the theorems below with `IsSeparableMatrix`. No statement about the paper's
kernels or the singular value decomposition is made.
-/

set_option linter.unusedSectionVars false

open scoped Kronecker ComplexOrder Topology
open Matrix Filter

namespace SeparableBelow

variable {ι m n κ : Type*}

/-- The complex number `η (1 + i μ)`. -/
noncomputable def amp (η μ : ℝ) : ℂ := (η : ℂ) * (1 + Complex.I * (μ : ℂ))

theorem amp_mul_conj (η μ : ℝ) :
    amp η μ * (starRingEnd ℂ) (amp η μ) = (η : ℂ) ^ 2 * (1 + (μ : ℂ) ^ 2) := by
  simp only [amp, map_mul, map_add, map_one, Complex.conj_ofReal, Complex.conj_I]
  linear_combination (-(η : ℂ) ^ 2 * (μ : ℂ) ^ 2) * Complex.I_sq

theorem amp_sq (η μ : ℝ) :
    amp η μ ^ 2 = (η : ℂ) ^ 2 * (1 - (μ : ℂ) ^ 2 + 2 * Complex.I * (μ : ℂ)) := by
  simp only [amp]
  linear_combination ((η : ℂ) ^ 2 * (μ : ℂ) ^ 2) * Complex.I_sq

theorem conj_amp_sq (η μ : ℝ) :
    (starRingEnd ℂ) (amp η μ) ^ 2 =
      (η : ℂ) ^ 2 * (1 - (μ : ℂ) ^ 2 - 2 * Complex.I * (μ : ℂ)) := by
  simp only [amp, map_mul, map_add, map_one, Complex.conj_ofReal, Complex.conj_I]
  linear_combination ((η : ℂ) ^ 2 * (μ : ℂ) ^ 2) * Complex.I_sq

/-- The four values of `c`. -/
noncomputable def cAmp (C r η : ℝ) : Fin 4 → ℂ :=
  ![amp η (C + r), -amp η (C + r), amp η (C - r), -amp η (C - r)]

/-- The four values of `d`. -/
noncomputable def dAmp (C r η : ℝ) : Fin 4 → ℂ :=
  ![amp η (C + r), -amp η (C + r), -amp η (C - r), amp η (C - r)]

/-- The equal-weight mixture of four product matrices that replaces the Gaussian average. -/
noncomputable def mixture (C r η : ℝ) (u : m → ℝ) (v : n → ℝ) : Matrix (m × n) (m × n) ℂ :=
  ∑ k : Fin 4, (1 / 4 : ℝ) •
    (vecMulVec (fun a => 1 + cAmp C r η k * (u a : ℂ))
        (star fun a => 1 + cAmp C r η k * (u a : ℂ)) ⊗ₖ
      vecMulVec (fun b => 1 + dAmp C r η k * (v b : ℂ))
        (star fun b => 1 + dAmp C r η k * (v b : ℂ)))

/-- The mixture is separable, for all values of the parameters. -/
theorem mixture_isSeparable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (C r η : ℝ) (u : m → ℝ) (v : n → ℝ) : IsSeparableMatrix (mixture C r η u v) :=
  IsSeparableMatrix.of_sum _ _ _ (fun _ => by norm_num)
    (fun _ => posSemidef_vecMulVec_self_star _) (fun _ => posSemidef_vecMulVec_self_star _)

/-- The second-order form `q` in the coordinates `U = u a`, `U' = u a'`, `V = v b`,
`V' = v b'`. -/
noncomputable def Qc (C r U U' V V' : ℝ) : ℂ :=
  (r : ℂ) * U * U' + (r : ℂ) * V * V' + (Complex.I - C) * U * V + (-Complex.I - C) * U' * V' +
    (C : ℂ) * U * V' + (C : ℂ) * U' * V

/-- The coefficient of the fourth-order remainder. -/
noncomputable def ρc (C r : ℝ) : ℝ :=
  ((1 + (C + r) ^ 2) ^ 2 + (1 + (C - r) ^ 2) ^ 2) / 2

/-- **The mixture is a polynomial of degree two in `η²`**: odd orders cancel, and the
first-order term is the form `q`. Uses `r² = 1 + C²`. -/
theorem mixture_apply (C r η : ℝ) (u : m → ℝ) (v : n → ℝ) (hr : r ^ 2 = 1 + C ^ 2)
    (x y : m × n) :
    mixture C r η u v x y =
      1 + (η : ℂ) ^ 2 * (2 * r * Qc C r (u x.1) (u y.1) (v x.2) (v y.2)) +
        (η : ℂ) ^ 4 * ((ρc C r : ℂ) * ((u x.1 : ℂ) * u y.1 * v x.2 * v y.2)) := by
  have hrC : (r : ℂ) ^ 2 = 1 + (C : ℂ) ^ 2 := by exact_mod_cast hr
  have hP1 := amp_mul_conj η (C + r)
  have hP2 := amp_mul_conj η (C - r)
  have hS1 := amp_sq η (C + r)
  have hS2 := amp_sq η (C - r)
  have hB1 := conj_amp_sq η (C + r)
  have hB2 := conj_amp_sq η (C - r)
  simp only [mixture, Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_four, kroneckerMap_apply,
    vecMulVec_apply, Pi.star_apply, cAmp, dAmp, Matrix.cons_val, Complex.real_smul,
    Complex.star_def, map_add, map_mul, map_neg, map_one, Complex.conj_ofReal, Qc, ρc]
  push_cast at hP1 hP2 hS1 hS2 hB1 hB2 ⊢
  generalize amp η (C + r) = c1 at *
  generalize amp η (C - r) = c2 at *
  generalize (starRingEnd ℂ) c1 = b1 at *
  generalize (starRingEnd ℂ) c2 = b2 at *
  generalize (u x.1 : ℂ) = U
  generalize (u y.1 : ℂ) = U'
  generalize (v x.2 : ℂ) = V
  generalize (v y.2 : ℂ) = V'
  linear_combination (1 / 2 : ℂ) * (U * U' + V * V' + U * V' + U' * V) * hP1 +
    (1 / 2 : ℂ) * (U * U' + V * V' - U * V' - U' * V) * hP2 +
    (1 / 2 : ℂ) * (U * V) * hS1 - (1 / 2 : ℂ) * (U * V) * hS2 +
    (1 / 2 : ℂ) * (U' * V') * hB1 - (1 / 2 : ℂ) * (U' * V') * hB2 +
    (1 / 2 : ℂ) * (U * U' * V * V') * (c1 * b1 + (η : ℂ) ^ 2 * (1 + ((C : ℂ) + r) ^ 2)) * hP1 +
    (1 / 2 : ℂ) * (U * U' * V * V') * (c2 * b2 + (η : ℂ) ^ 2 * (1 + ((C : ℂ) - r) ^ 2)) * hP2 +
    (-(η : ℂ) ^ 2 * (U * U' + V * V')) * hrC

/-- **The generator is `s q` plus local terms.** Holds for every `r`. -/
theorem gen_split (C s r : ℝ) (u : m → ℝ) (v : n → ℝ) (x y : m × n) :
    SinglePair.gen C C (C * s) s u v x y =
      (s : ℂ) * Qc C r (u x.1) (u y.1) (v x.2) (v y.2) +
        ((C - s * r : ℝ) : ℂ) * ((u x.1 : ℂ) * u y.1) +
        ((C - s * r : ℝ) : ℂ) * ((v x.2 : ℂ) * v y.2) -
        ((C / 2 * (u x.1 ^ 2 + u y.1 ^ 2 + v x.2 ^ 2 + v y.2 ^ 2) : ℝ) : ℂ) := by
  simp only [SinglePair.gen, of_apply, Qc]
  push_cast
  ring

/-- `(1 + (a/N) q + (a/N)² w)^N → exp (a q)`. -/
theorem tendsto_pow_exp (a q w : ℂ) :
    Tendsto (fun N : ℕ => (1 + (a / N * q + (a / N) ^ 2 * w)) ^ N) atTop
      (𝓝 (Complex.exp (a * q))) := by
  refine Complex.tendsto_one_add_pow_exp_of_tendsto ?_
  have h : Tendsto (fun N : ℕ => a * q + a ^ 2 * w * (N : ℂ)⁻¹) atTop (𝓝 (a * q)) := by
    simpa using (tendsto_const_nhds (x := a * q)).add
      ((tendsto_const_nhds (x := a ^ 2 * w)).mul
        (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)))
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  field_simp

section Fin

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The matrix `exp (t s q)` is a limit of separable matrices**, for `s ≥ 0`, `t ≥ 0`,
`r > 0`, `r² = 1 + C²`. No threshold condition. -/
theorem expQ_isSeparableLimit {C r s t : ℝ} (hr : r ^ 2 = 1 + C ^ 2) (hr0 : 0 < r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (u : m → ℝ) (v : n → ℝ) :
    IsSeparableLimit (of fun x y : m × n =>
      Complex.exp (t * (s * Qc C r (u x.1) (u y.1) (v x.2) (v y.2)))) := by
  have ha : 0 ≤ t * s / (2 * r) := by positivity
  refine IsSeparableLimit.of_tendsto
    (F := fun N => (mixture C r (Real.sqrt (t * s / (2 * r) / N)) u v).hadamardPow N)
    (fun N => (mixture_isSeparable _ _ _ _ _).hadamardPow N) fun x y => ?_
  have hη : ∀ N : ℕ, ((Real.sqrt (t * s / (2 * r) / N) : ℝ) : ℂ) ^ 2 =
      ((t * s / (2 * r) : ℝ) : ℂ) / N := by
    intro N
    exact_mod_cast Real.sq_sqrt (div_nonneg ha (Nat.cast_nonneg N))
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have e : (t : ℂ) * (s * Qc C r (u x.1) (u y.1) (v x.2) (v y.2)) =
      ((t * s / (2 * r) : ℝ) : ℂ) * (2 * r * Qc C r (u x.1) (u y.1) (v x.2) (v y.2)) := by
    push_cast
    field_simp
  rw [of_apply, e]
  refine (tendsto_pow_exp _ _ ((ρc C r : ℂ) * ((u x.1 : ℂ) * u y.1 * v x.2 * v y.2))).congr
    fun N => ?_
  rw [hadamardPow_apply, mixture_apply _ _ _ _ _ hr,
    show ∀ z : ℂ, z ^ 4 = (z ^ 2) ^ 2 from fun z => by ring, hη]
  ring

end Fin

/-- The local factor on one body: `δ a · conj (δ a') · exp (t k u u')` with
`δ a = exp (−t C u² / 2)`. -/
noncomputable def localFactor (t C k : ℝ) (u : ι → ℝ) : Matrix ι ι ℂ :=
  of fun a a' => Complex.exp ((-(t * C * u a ^ 2 / 2) : ℝ) : ℂ) *
    star (Complex.exp ((-(t * C * u a' ^ 2 / 2) : ℝ) : ℂ)) *
    Complex.exp (t * (k • vecMulVec (fun a => (u a : ℂ)) (star fun a => (u a : ℂ))) a a')

/-- The local factor is positive semidefinite when `k ≥ 0` and `t ≥ 0`. This is the one place
where the threshold enters, through `k = C − s r ≥ 0`. -/
theorem localFactor_posSemidef [Fintype ι] {t k : ℝ} (C : ℝ) (u : ι → ℝ) (hk : 0 ≤ k)
    (ht : 0 ≤ t) : (localFactor t C k u).PosSemidef :=
  SinglePair.posSemidef_exp_kernel _ ((posSemidef_vecMulVec_self_star _).smul hk) ht

/-- The multiplier factorises: `exp (t Λ) = exp (t s q) ⊙ (local ⊗ₖ local)`. -/
theorem multiplier_eq (C s r t : ℝ) (u : m → ℝ) (v : n → ℝ) :
    (of fun x y => Complex.exp (t * SinglePair.gen C C (C * s) s u v x y) :
        Matrix (m × n) (m × n) ℂ) =
      (of fun x y : m × n => Complex.exp (t * (s * Qc C r (u x.1) (u y.1) (v x.2) (v y.2)))) ⊙
        (localFactor t C (C - s * r) u ⊗ₖ localFactor t C (C - s * r) v) := by
  ext x y
  simp only [of_apply, hadamard_apply, kroneckerMap_apply, localFactor, Matrix.smul_apply,
    vecMulVec_apply, Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
    gen_split C s r, Complex.real_smul, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

section Fin

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- One pair, `s ≥ 0`: below threshold the multiplier `exp (t Λ)` is a limit of separable
matrices. The hypothesis `s² (1 + C²) ≤ C²` is used once, to get `0 ≤ C − s √(1 + C²)`. -/
theorem pair_multiplier_isSeparableLimit_of_nonneg {C s : ℝ} (u : m → ℝ) (v : n → ℝ)
    (hC : 0 ≤ C) (hs0 : 0 ≤ s) (hs : s ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    IsSeparableLimit (of fun x y => Complex.exp (t * SinglePair.gen C C (C * s) s u v x y)) := by
  have hr : Real.sqrt (1 + C ^ 2) ^ 2 = 1 + C ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 < Real.sqrt (1 + C ^ 2) := Real.sqrt_pos.mpr (by positivity)
  -- the threshold: `s r ≤ C`
  have hk : 0 ≤ C - s * Real.sqrt (1 + C ^ 2) := by
    have h2 : (s * Real.sqrt (1 + C ^ 2)) ^ 2 ≤ C ^ 2 := by rw [mul_pow, hr]; exact hs
    linarith [(abs_le_of_sq_le_sq' h2 hC).2]
  rw [multiplier_eq C s (Real.sqrt (1 + C ^ 2)) t u v]
  exact (expQ_isSeparableLimit hr hr0 hs0 ht u v).hadamard
    (IsSeparableMatrix.kronecker (localFactor_posSemidef C u hk ht)
      (localFactor_posSemidef C v hk ht)).isSeparableLimit

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- Changing the sign of `s` is the same as changing the sign of the coordinate `v`. -/
theorem gen_neg (C s : ℝ) (u : m → ℝ) (v : n → ℝ) :
    SinglePair.gen C C (C * s) s u v = SinglePair.gen C C (C * -s) (-s) u fun b => -v b := by
  ext x y
  simp only [SinglePair.gen, of_apply]
  push_cast
  ring

/-- **One pair below threshold: the multiplier `exp (t Λ)` is a limit of separable
matrices.** For `C ≥ 0`, `s² (1 + C²) ≤ C²`, `t ≥ 0`; either sign of `s`. -/
theorem pair_multiplier_isSeparableLimit {C s : ℝ} (u : m → ℝ) (v : n → ℝ) (hC : 0 ≤ C)
    (hs : s ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    IsSeparableLimit (of fun x y => Complex.exp (t * SinglePair.gen C C (C * s) s u v x y)) := by
  rcases le_total 0 s with h | h
  · exact pair_multiplier_isSeparableLimit_of_nonneg u v hC h hs ht
  · rw [gen_neg]
    exact pair_multiplier_isSeparableLimit_of_nonneg u _ hC (neg_nonneg.mpr h)
      (by simpa using hs) ht

/-- **One pair below threshold: the evolution maps limits of separable matrices to limits of
separable matrices.** -/
theorem pair_evolve_isSeparableLimit {C s : ℝ} (u : m → ℝ) (v : n → ℝ) (hC : 0 ≤ C)
    (hs : s ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : IsSeparableLimit ρ) :
    IsSeparableLimit (evolve ρ (SinglePair.gen C C (C * s) s u v) t) :=
  hρ.evolve (pair_multiplier_isSeparableLimit u v hC hs ht)

/-- One pair below threshold: a separable matrix evolves into a limit of separable
matrices. -/
theorem pair_evolve_isSeparableLimit_of_separable {C s : ℝ} (u : m → ℝ) (v : n → ℝ)
    (hC : 0 ≤ C) (hs : s ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ} (ht : 0 ≤ t)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsSeparableMatrix ρ) :
    IsSeparableLimit (evolve ρ (SinglePair.gen C C (C * s) s u v) t) :=
  pair_evolve_isSeparableLimit u v hC hs ht hρ.isSeparableLimit

variable [Fintype κ]

/-- **General branch sets below threshold: the multiplier `exp (t Λ)` is a limit of separable
matrices.** Any finite set of modes, local phases included. -/
theorem general_multiplier_isSeparableLimit {C : ℝ} {s : κ → ℝ} (x : κ → m → ℝ)
    (y : κ → n → ℝ) (φA : m → ℝ) (φB : n → ℝ) (hC : 0 ≤ C)
    (hs : ∀ i, s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    IsSeparableLimit (of fun p q => Complex.exp (t * GeneralBranch.gen C s x y φA φB p q)) := by
  convert (IsSeparableLimit.prod Finset.univ _ fun i _ =>
    pair_multiplier_isSeparableLimit (x i) (y i) hC (hs i) ht).hadamard
    (IsSeparableMatrix.rankOne (fun a : m => Complex.exp (Complex.I * ((t * φA a : ℝ) : ℂ)))
      (fun b : n => Complex.exp (Complex.I * ((t * φB b : ℝ) : ℂ)))).isSeparableLimit using 1
  ext p q
  simp only [of_apply, hadamard_apply, GeneralBranch.exp_gen]
  congr 1
  simp only [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- **General branch sets below threshold: the evolution maps limits of separable matrices to
limits of separable matrices.** -/
theorem general_evolve_isSeparableLimit {C : ℝ} {s : κ → ℝ} (x : κ → m → ℝ) (y : κ → n → ℝ)
    (φA : m → ℝ) (φB : n → ℝ) (hC : 0 ≤ C) (hs : ∀ i, s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ}
    (ht : 0 ≤ t) {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsSeparableLimit ρ) :
    IsSeparableLimit (evolve ρ (GeneralBranch.gen C s x y φA φB) t) :=
  hρ.evolve (general_multiplier_isSeparableLimit x y φA φB hC hs ht)

/-- General branch sets below threshold: a separable matrix evolves into a limit of separable
matrices. -/
theorem general_evolve_isSeparableLimit_of_separable {C : ℝ} {s : κ → ℝ} (x : κ → m → ℝ)
    (y : κ → n → ℝ) (φA : m → ℝ) (φB : n → ℝ) (hC : 0 ≤ C)
    (hs : ∀ i, s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ} (ht : 0 ≤ t)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsSeparableMatrix ρ) :
    IsSeparableLimit (evolve ρ (GeneralBranch.gen C s x y φA φB) t) :=
  general_evolve_isSeparableLimit x y φA φB hC hs ht hρ.isSeparableLimit

/-- **Control, above threshold.** If one mode `i₀` has `C² < s i₀ ² (1 + C²)` and dual vectors
`q`, `r` isolate it, a product state with real non-zero amplitudes is not a limit of separable
matrices for all `t` in some interval `(0, ε)`. So the threshold hypothesis of
`general_evolve_isSeparableLimit` cannot be dropped. -/
theorem exists_forall_not_isSeparableLimit [DecidableEq κ] {C : ℝ} {s : κ → ℝ} {x : κ → m → ℝ}
    {y : κ → n → ℝ} {i₀ : κ} {q : m → ℝ} {r : n → ℝ} (φA : m → ℝ) (φB : n → ℝ) (hC : 0 < C)
    (hs : C ^ 2 < s i₀ ^ 2 * (1 + C ^ 2)) (hq0 : ∑ a, q a = 0) (hr0 : ∑ b, r b = 0)
    (hq : ∀ i, ∑ a, q a * x i a = if i = i₀ then 1 else 0)
    (hr : ∀ i, ∑ b, r b * y i b = if i = i₀ then 1 else 0) {ψ : m → ℝ} {φ : n → ℝ}
    (hψ : ∀ a, ψ a ≠ 0) (hφ : ∀ b, φ b ≠ 0) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → ¬ IsSeparableLimit
      (evolve (GeneralBranch.prodState ψ φ) (GeneralBranch.gen C s x y φA φB) t) := by
  obtain ⟨ε, hε, H⟩ := GeneralBranch.exists_forall_not_posSemidef_partialTranspose φA φB hC hs
    hq0 hr0 hq hr hψ hφ
  exact ⟨ε, hε, fun t ht htε h => H t ht htε h.partialTranspose_posSemidef⟩

/-- **Both directions, at the level of limits of separable matrices.** Suppose every mode has
dual vectors and `C > 0`. A product state with real non-zero amplitudes is a limit of separable
matrices at all times `t ≥ 0` exactly when every mode is at or below threshold. -/
theorem isSeparableLimit_forall_iff [DecidableEq κ] {C : ℝ} {s : κ → ℝ} {x : κ → m → ℝ}
    {y : κ → n → ℝ} (φA : m → ℝ) (φB : n → ℝ) (hC : 0 < C)
    (hdual : ∀ i₀, ∃ (q : m → ℝ) (r : n → ℝ), ∑ a, q a = 0 ∧ ∑ b, r b = 0 ∧
      (∀ i, ∑ a, q a * x i a = if i = i₀ then 1 else 0) ∧
      (∀ i, ∑ b, r b * y i b = if i = i₀ then 1 else 0))
    {ψ : m → ℝ} {φ : n → ℝ} (hψ : ∀ a, ψ a ≠ 0) (hφ : ∀ b, φ b ≠ 0) :
    (∀ t : ℝ, 0 ≤ t → IsSeparableLimit
        (evolve (GeneralBranch.prodState ψ φ) (GeneralBranch.gen C s x y φA φB) t)) ↔
      ∀ i, s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2 := by
  constructor
  · intro h
    exact (GeneralBranch.partialTranspose_posSemidef_forall_iff φA φB hC hdual hψ hφ).mp
      fun t ht => (h t ht).partialTranspose_posSemidef
  · intro h t ht
    exact general_evolve_isSeparableLimit_of_separable x y φA φB hC.le h ht
      (GeneralBranch.prodState_isSeparable ψ φ)

end Fin

end SeparableBelow

#print axioms SeparableBelow.mixture_isSeparable
#print axioms SeparableBelow.mixture_apply
#print axioms SeparableBelow.gen_split
#print axioms SeparableBelow.expQ_isSeparableLimit
#print axioms SeparableBelow.pair_multiplier_isSeparableLimit
#print axioms SeparableBelow.pair_evolve_isSeparableLimit_of_separable
#print axioms SeparableBelow.general_multiplier_isSeparableLimit
#print axioms SeparableBelow.general_evolve_isSeparableLimit_of_separable
#print axioms SeparableBelow.exists_forall_not_isSeparableLimit
#print axioms SeparableBelow.isSeparableLimit_forall_iff
