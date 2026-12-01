import QgcLean.GeneralBranch

/-!
# General finite branch sets above threshold: not separable at small times

Setting and generator as in `GeneralBranch` (coordinates `x i a`, `y i b`, singular values
`s i`, noise strength `C`, local phases; all taken as given). This file formalises the entangling
direction of the criterion, part (a) of the paper's Theorem 3.2, at first order in `t`.

Assumed, as hypotheses of the theorems:

* one mode `i₀` is above threshold, `C² < s_{i₀}² (1 + C²)`, and `C > 0`;
* "dual" real vectors `q : m → ℝ`, `r : n → ℝ` with `∑ q = 0`, `∑ r = 0`,
  `∑ a, q a · x_i a = [i = i₀]` and `∑ b, r b · y_i b = [i = i₀]`. In the note the orthonormal
  canonical bases provide them; here their existence is a hypothesis;
* the initial matrix is the product state `(ψ ψ†) ⊗ₖ (φ φ†)` (`prodState`) with real amplitudes,
  all non-zero. No sign condition and no normalisation.

Proved here, in plain words (`m`, `n`, `κ` finite):

* the partially transposed generator is a sum over modes of four rank-one terms plus a function
  of the row index plus a function of the column index, so on two vectors with zero sum its
  bilinear form is a sum over modes of products of the moments `∑ w x_i`, `∑ w y_i`
  (`bilin_decomp`, `bilin_partialTranspose_gen`). The local phases drop out here;
* for the test vector `χ = α ψ ⊗ (r/φ) + β (q/ψ) ⊗ φ` (`chi`) the weighted vector `ψ φ χ` is
  `α ψ² ⊗ r + β q ⊗ φ²` (`mul_chi`), it has zero sum, and its moments vanish except at mode `i₀`
  (`sum_wfun`, `sum_wfun_x`, `sum_wfun_y`);
* hence the partial transpose of the product state has zero expectation in `χ`
  (`quadForm_zero`), and the first-order coefficient is the quadratic form of the block
  `[[C, −s(C + i)], [−s(C − i), C]]`, `s = s_{i₀}`, in `(α ∑ψ², β ∑φ²)` (`quadForm_first`);
* with `α = s (C + i) ∑φ²`, `β = C ∑ψ²` the coefficient is
  `C (∑ψ² ∑φ²)² (C² − s² (1 + C²)) < 0`, so the partial transpose of the evolved state is not
  positive semidefinite, and the evolved state is not separable, for all `t` in some interval
  `(0, ε)` (`exists_forall_not_posSemidef_partialTranspose`,
  `exists_forall_not_isSeparableMatrix`). The threshold hypothesis is used exactly once, for
  the sign of this number;
* packaged with `GeneralBranch`: if every mode has dual vectors, the evolved product state has
  a positive semidefinite partial transpose at all `t ≥ 0` if and only if every mode satisfies
  `s_i² (1 + C²) ≤ C²` (`partialTranspose_posSemidef_forall_iff`); and if it is separable at
  all `t ≥ 0` then every mode satisfies that inequality
  (`threshold_of_forall_isSeparableMatrix`);
* control: two branches per body, one mode (`twoBranch_control`).

Not proved here:

* complex amplitudes: in this file the amplitudes are real by hypothesis. The reduction by
  local diagonal unitaries is in `ComplexAmplitudes`;
* existence of the dual vectors, and the singular-value decomposition behind `x`, `y`, `s`:
  both are in `CanonicalCoordinates`, not here;
* the converse "below threshold implies separable": `GeneralBranch` gives only a positive
  partial transpose, so the packaged equivalence here is about the partial-transpose test
  (`SeparableBelow` gives the equivalence for limits of separable matrices);
* anything beyond first order in `t`: no bound on `ε`;
* the link to `TwoBranch`, whose generator is parametrised by kernel values `F`, `DA`, `DB`
  and not by canonical coordinates. `TwoBranch` is not derived from this file.
-/

open scoped ComplexOrder Kronecker
open Matrix

namespace GeneralBranch

variable {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]

/-- A bilinear form whose kernel is a sum over modes plus a function of the row index alone
plus a function of the column index alone: on vectors with zero sum only the mode terms
contribute. -/
theorem bilin_decomp (w' w : m × n → ℂ) (hw' : ∑ p, w' p = 0) (hw : ∑ p, w p = 0)
    (E : κ → m × n → m × n → ℂ) (F G : m × n → ℂ) :
    ∑ p, ∑ q, w' p * (∑ i, E i p q + F p + G q) * w q =
      ∑ i, ∑ p, ∑ q, w' p * E i p q * w q := by
  have h1 : ∑ p, ∑ q, w' p * F p * w q = 0 := by
    simp [← Finset.mul_sum, hw]
  have h2 : ∑ p, ∑ q, w' p * G q * w q = 0 := by
    rw [Finset.sum_comm]
    simp [mul_assoc, ← Finset.sum_mul, hw']
  simp only [mul_add, add_mul, Finset.sum_add_distrib, h1, h2, add_zero, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]

/-- The bilinear form of the partially transposed generator on two vectors with zero sum. -/
theorem bilin_partialTranspose_gen (C : ℝ) (s : κ → ℝ) (x : κ → m → ℝ) (y : κ → n → ℝ)
    (φA : m → ℝ) (φB : n → ℝ) (w' w : m × n → ℂ) (hw' : ∑ p, w' p = 0) (hw : ∑ p, w p = 0) :
    ∑ p, ∑ q, w' p * partialTranspose (gen C s x y φA φB) p q * w q =
      ∑ i, ((C : ℂ) * ((∑ p, w' p * (x i p.1 : ℂ)) * (∑ q, w q * (x i q.1 : ℂ))) +
        (C : ℂ) * ((∑ p, w' p * (y i p.2 : ℂ)) * (∑ q, w q * (y i q.2 : ℂ))) -
        (s i : ℂ) * ((C : ℂ) - Complex.I) *
          ((∑ p, w' p * (x i p.1 : ℂ)) * (∑ q, w q * (y i q.2 : ℂ))) -
        (s i : ℂ) * ((C : ℂ) + Complex.I) *
          ((∑ p, w' p * (y i p.2 : ℂ)) * (∑ q, w q * (x i q.1 : ℂ)))) := by
  have key : ∀ p q : m × n, partialTranspose (gen C s x y φA φB) p q =
      ∑ i, ((C : ℂ) * ((x i p.1 : ℂ) * (x i q.1 : ℂ)) + (C : ℂ) * ((y i p.2 : ℂ) * (y i q.2 : ℂ)) -
        (s i : ℂ) * ((C : ℂ) - Complex.I) * ((x i p.1 : ℂ) * (y i q.2 : ℂ)) -
        (s i : ℂ) * ((C : ℂ) + Complex.I) * ((y i p.2 : ℂ) * (x i q.1 : ℂ))) +
      (∑ i, (-(C : ℂ) / 2 * (x i p.1 : ℂ) ^ 2 - (C : ℂ) / 2 * (y i p.2 : ℂ) ^ 2 +
          (C : ℂ) * (s i : ℂ) * (x i p.1 : ℂ) * (y i p.2 : ℂ)) +
        (Complex.I * (φA p.1 : ℂ) - Complex.I * (φB p.2 : ℂ))) +
      (∑ i, (-(C : ℂ) / 2 * (x i q.1 : ℂ) ^ 2 - (C : ℂ) / 2 * (y i q.2 : ℂ) ^ 2 +
          (C : ℂ) * (s i : ℂ) * (x i q.1 : ℂ) * (y i q.2 : ℂ)) +
        (Complex.I * (φB q.2 : ℂ) - Complex.I * (φA q.1 : ℂ))) := by
    intro p q
    simp only [partialTranspose, gen, SinglePair.gen, of_apply]
    rw [show ∀ a b c d e : ℂ, a + (b + c) + (d + e) = (a + b + d) + (c + e) from
      fun _ _ _ _ _ => by ring, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    · push_cast
      ring
  simp only [key]
  rw [bilin_decomp w' w hw' hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-- A vector of the form `α A(a) r(b) + β q(a) B(b)`. -/
noncomputable def wfun (α β : ℂ) (A q : m → ℝ) (B r : n → ℝ) : m × n → ℂ :=
  fun p => α * ((A p.1 * r p.2 : ℝ) : ℂ) + β * ((q p.1 * B p.2 : ℝ) : ℂ)

omit [Fintype κ] in
theorem sum_wfun_mul (α β : ℂ) (A q : m → ℝ) (B r : n → ℝ) (f : m → ℝ) (g : n → ℝ) :
    ∑ p, wfun α β A q B r p * ((f p.1 * g p.2 : ℝ) : ℂ) =
      α * (((∑ a, A a * f a) * (∑ b, r b * g b) : ℝ) : ℂ) +
        β * (((∑ a, q a * f a) * (∑ b, B b * g b) : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]
  simp only [wfun]
  push_cast
  simp only [Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

section Dual

variable {C : ℝ} {s : κ → ℝ} {x : κ → m → ℝ} {y : κ → n → ℝ} {i₀ : κ} {q : m → ℝ} {r : n → ℝ}
  [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem sum_wfun (α β : ℂ) (A : m → ℝ) (B : n → ℝ) (hq0 : ∑ a, q a = 0) (hr0 : ∑ b, r b = 0) :
    ∑ p, wfun α β A q B r p = 0 := by
  have h := sum_wfun_mul α β A q B r (fun _ => 1) (fun _ => 1)
  simpa [hq0, hr0] using h

omit [Fintype κ] in
theorem sum_wfun_x (α β : ℂ) (A : m → ℝ) (B : n → ℝ) (hr0 : ∑ b, r b = 0)
    (hq : ∀ i, ∑ a, q a * x i a = if i = i₀ then 1 else 0) (i : κ) :
    ∑ p, wfun α β A q B r p * (x i p.1 : ℂ) =
      if i = i₀ then β * ((∑ b, B b : ℝ) : ℂ) else 0 := by
  have h := sum_wfun_mul α β A q B r (x i) (fun _ => 1)
  simp only [mul_one, hr0, hq i, mul_zero, Complex.ofReal_zero, zero_add] at h
  rw [h]
  split_ifs <;> simp

omit [Fintype κ] in
theorem sum_wfun_y (α β : ℂ) (A : m → ℝ) (B : n → ℝ) (hq0 : ∑ a, q a = 0)
    (hr : ∀ i, ∑ b, r b * y i b = if i = i₀ then 1 else 0) (i : κ) :
    ∑ p, wfun α β A q B r p * (y i p.2 : ℂ) =
      if i = i₀ then α * ((∑ a, A a : ℝ) : ℂ) else 0 := by
  have h := sum_wfun_mul α β A q B r (fun _ => 1) (y i)
  simp only [mul_one, one_mul, hq0, hr i, zero_mul, Complex.ofReal_zero, mul_zero, add_zero] at h
  rw [h]
  split_ifs <;> simp

/-- The bilinear form of the partially transposed generator on two vectors built from the dual
vectors `q`, `r` of one mode `i₀`: only that mode contributes, and what is left is the 2 × 2
block `[[C, -s (C + i)], [-s (C - i), C]]`. -/
theorem bilin_wfun (φA : m → ℝ) (φB : n → ℝ) (α' β' α β : ℂ) (A : m → ℝ) (B : n → ℝ)
    (hq0 : ∑ a, q a = 0) (hr0 : ∑ b, r b = 0)
    (hq : ∀ i, ∑ a, q a * x i a = if i = i₀ then 1 else 0)
    (hr : ∀ i, ∑ b, r b * y i b = if i = i₀ then 1 else 0) :
    ∑ p, ∑ p', wfun α' β' A q B r p * partialTranspose (gen C s x y φA φB) p p' *
        wfun α β A q B r p' =
      (C : ℂ) * ((β' * ((∑ b, B b : ℝ) : ℂ)) * (β * ((∑ b, B b : ℝ) : ℂ))) +
        (C : ℂ) * ((α' * ((∑ a, A a : ℝ) : ℂ)) * (α * ((∑ a, A a : ℝ) : ℂ))) -
        (s i₀ : ℂ) * ((C : ℂ) - Complex.I) *
          ((β' * ((∑ b, B b : ℝ) : ℂ)) * (α * ((∑ a, A a : ℝ) : ℂ))) -
        (s i₀ : ℂ) * ((C : ℂ) + Complex.I) *
          ((α' * ((∑ a, A a : ℝ) : ℂ)) * (β * ((∑ b, B b : ℝ) : ℂ))) := by
  rw [bilin_partialTranspose_gen C s x y φA φB _ _ (sum_wfun α' β' A B hq0 hr0)
    (sum_wfun α β A B hq0 hr0)]
  simp only [sum_wfun_x _ _ A B hr0 hq, sum_wfun_y _ _ A B hq0 hr]
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-- The product state `(ψ ψ†) ⊗ₖ (φ φ†)` with real amplitudes `ψ`, `φ`. -/
noncomputable def prodState (ψ : m → ℝ) (φ : n → ℝ) : Matrix (m × n) (m × n) ℂ :=
  vecMulVec (fun a => (ψ a : ℂ)) (star fun a => (ψ a : ℂ)) ⊗ₖ
    vecMulVec (fun b => (φ b : ℂ)) (star fun b => (φ b : ℂ))

omit [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ] in
theorem partialTranspose_prodState_apply (ψ : m → ℝ) (φ : n → ℝ) (p p' : m × n) :
    partialTranspose (prodState ψ φ) p p' =
      ((ψ p.1 * φ p.2 : ℝ) : ℂ) * ((ψ p'.1 * φ p'.2 : ℝ) : ℂ) := by
  simp [partialTranspose, prodState, vecMulVec_apply]
  ring

omit [Fintype κ] [DecidableEq κ] in
/-- The product state is separable. -/
theorem prodState_isSeparable [DecidableEq m] [DecidableEq n] (ψ : m → ℝ) (φ : n → ℝ) :
    IsSeparableMatrix (prodState ψ φ) :=
  IsSeparableMatrix.kronecker (posSemidef_vecMulVec_self_star _)
    (posSemidef_vecMulVec_self_star _)

/-- The test vector `χ = α ψ ⊗ (r / φ) + β (q / ψ) ⊗ φ`. -/
noncomputable def chi (α β : ℂ) (ψ q : m → ℝ) (φ r : n → ℝ) : m × n → ℂ :=
  fun p => α * ((ψ p.1 * (r p.2 / φ p.2) : ℝ) : ℂ) + β * ((q p.1 / ψ p.1 * φ p.2 : ℝ) : ℂ)

omit [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ] in
theorem star_chi (α β : ℂ) (ψ q : m → ℝ) (φ r : n → ℝ) (p : m × n) :
    star (chi α β ψ q φ r p) = chi (star α) (star β) ψ q φ r p := by
  simp only [chi, Complex.star_def, map_add, map_mul, Complex.conj_ofReal]

omit [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ] in
theorem mul_chi (α β : ℂ) {ψ : m → ℝ} {φ : n → ℝ} (hψ : ∀ a, ψ a ≠ 0) (hφ : ∀ b, φ b ≠ 0)
    (p : m × n) :
    ((ψ p.1 * φ p.2 : ℝ) : ℂ) * chi α β ψ q φ r p =
      wfun α β (fun a => ψ a ^ 2) q (fun b => φ b ^ 2) r p := by
  have h1 : (ψ p.1 : ℂ) ≠ 0 := by exact_mod_cast hψ p.1
  have h2 : (φ p.2 : ℂ) ≠ 0 := by exact_mod_cast hφ p.2
  simp only [chi, wfun]
  push_cast
  field_simp

omit [Fintype κ] [DecidableEq κ] in
/-- The partial transpose of the product state has zero expectation in the test vector. -/
theorem quadForm_zero (α β : ℂ) {ψ : m → ℝ} {φ : n → ℝ} (hψ : ∀ a, ψ a ≠ 0)
    (hφ : ∀ b, φ b ≠ 0) (hq0 : ∑ a, q a = 0) (hr0 : ∑ b, r b = 0) :
    star (chi α β ψ q φ r) ⬝ᵥ (partialTranspose (prodState ψ φ) *ᵥ chi α β ψ q φ r) = 0 := by
  have h : ∀ p p' : m × n, star (chi α β ψ q φ r) p *
      (partialTranspose (prodState ψ φ) p p' * chi α β ψ q φ r p') =
      wfun (star α) (star β) (fun a => ψ a ^ 2) q (fun b => φ b ^ 2) r p *
        wfun α β (fun a => ψ a ^ 2) q (fun b => φ b ^ 2) r p' := by
    intro p p'
    rw [Pi.star_apply, star_chi, partialTranspose_prodState_apply, ← mul_chi _ _ hψ hφ,
      ← mul_chi _ _ hψ hφ]
    ring
  simp only [dotProduct, mulVec, Finset.mul_sum, h]
  rw [← Finset.sum_mul_sum, sum_wfun α β _ _ hq0 hr0, mul_zero]

/-- The first-order coefficient of the test vector: the 2 × 2 block of mode `i₀`. -/
theorem quadForm_first (φA : m → ℝ) (φB : n → ℝ) (α β : ℂ) {ψ : m → ℝ} {φ : n → ℝ}
    (hψ : ∀ a, ψ a ≠ 0) (hφ : ∀ b, φ b ≠ 0) (hq0 : ∑ a, q a = 0) (hr0 : ∑ b, r b = 0)
    (hq : ∀ i, ∑ a, q a * x i a = if i = i₀ then 1 else 0)
    (hr : ∀ i, ∑ b, r b * y i b = if i = i₀ then 1 else 0) :
    star (chi α β ψ q φ r) ⬝ᵥ
        (partialTranspose (prodState ψ φ ⊙ gen C s x y φA φB) *ᵥ chi α β ψ q φ r) =
      (C : ℂ) * ((star β * ((∑ b, φ b ^ 2 : ℝ) : ℂ)) * (β * ((∑ b, φ b ^ 2 : ℝ) : ℂ))) +
        (C : ℂ) * ((star α * ((∑ a, ψ a ^ 2 : ℝ) : ℂ)) * (α * ((∑ a, ψ a ^ 2 : ℝ) : ℂ))) -
        (s i₀ : ℂ) * ((C : ℂ) - Complex.I) *
          ((star β * ((∑ b, φ b ^ 2 : ℝ) : ℂ)) * (α * ((∑ a, ψ a ^ 2 : ℝ) : ℂ))) -
        (s i₀ : ℂ) * ((C : ℂ) + Complex.I) *
          ((star α * ((∑ a, ψ a ^ 2 : ℝ) : ℂ)) * (β * ((∑ b, φ b ^ 2 : ℝ) : ℂ))) := by
  have h : ∀ p p' : m × n, star (chi α β ψ q φ r) p *
      (partialTranspose (prodState ψ φ ⊙ gen C s x y φA φB) p p' * chi α β ψ q φ r p') =
      wfun (star α) (star β) (fun a => ψ a ^ 2) q (fun b => φ b ^ 2) r p *
        partialTranspose (gen C s x y φA φB) p p' *
        wfun α β (fun a => ψ a ^ 2) q (fun b => φ b ^ 2) r p' := by
    intro p p'
    rw [Pi.star_apply, star_chi, partialTranspose_hadamard, hadamard_apply,
      partialTranspose_prodState_apply, ← mul_chi _ _ hψ hφ, ← mul_chi _ _ hψ hφ]
    ring
  simp only [dotProduct, mulVec, Finset.mul_sum, h]
  exact bilin_wfun φA φB _ _ _ _ _ _ hq0 hr0 hq hr

/-- **Above threshold, small times: the partial transpose turns negative.** -/
theorem exists_forall_not_posSemidef_partialTranspose (φA : m → ℝ) (φB : n → ℝ) (hC : 0 < C)
    (hs : C ^ 2 < s i₀ ^ 2 * (1 + C ^ 2)) (hq0 : ∑ a, q a = 0) (hr0 : ∑ b, r b = 0)
    (hq : ∀ i, ∑ a, q a * x i a = if i = i₀ then 1 else 0)
    (hr : ∀ i, ∑ b, r b * y i b = if i = i₀ then 1 else 0) {ψ : m → ℝ} {φ : n → ℝ}
    (hψ : ∀ a, ψ a ≠ 0) (hφ : ∀ b, φ b ≠ 0) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε →
      ¬ (partialTranspose (evolve (prodState ψ φ) (gen C s x y φA φB) t)).PosSemidef := by
  have hm : Nonempty m := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hq i₀
  have hn : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hr i₀
  have hA : 0 < ∑ a, ψ a ^ 2 :=
    Finset.sum_pos (fun a _ => lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (hψ a)).symm)
      Finset.univ_nonempty
  have hB : 0 < ∑ b, φ b ^ 2 :=
    Finset.sum_pos (fun b _ => lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (hφ b)).symm)
      Finset.univ_nonempty
  refine exists_forall_not_posSemidef_partialTranspose_evolve
    (χ := chi (((s i₀ * ∑ b, φ b ^ 2 : ℝ) : ℂ) * ((C : ℂ) + Complex.I))
      ((C * ∑ a, ψ a ^ 2 : ℝ) : ℂ) ψ q φ r) ?_ ?_
  · rw [quadForm_zero _ _ hψ hφ hq0 hr0, Complex.zero_re]
  · rw [quadForm_first φA φB _ _ hψ hφ hq0 hr0 hq hr]
    have e : ∀ NA NB : ℝ,
        (C : ℂ) * ((star ((C * NA : ℝ) : ℂ) * (NB : ℂ)) * (((C * NA : ℝ) : ℂ) * (NB : ℂ))) +
        (C : ℂ) * ((star (((s i₀ * NB : ℝ) : ℂ) * ((C : ℂ) + Complex.I)) * (NA : ℂ)) *
          ((((s i₀ * NB : ℝ) : ℂ) * ((C : ℂ) + Complex.I)) * (NA : ℂ))) -
        (s i₀ : ℂ) * ((C : ℂ) - Complex.I) *
          ((star ((C * NA : ℝ) : ℂ) * (NB : ℂ)) *
            ((((s i₀ * NB : ℝ) : ℂ) * ((C : ℂ) + Complex.I)) * (NA : ℂ))) -
        (s i₀ : ℂ) * ((C : ℂ) + Complex.I) *
          ((star (((s i₀ * NB : ℝ) : ℂ) * ((C : ℂ) + Complex.I)) * (NA : ℂ)) *
            (((C * NA : ℝ) : ℂ) * (NB : ℂ))) =
        ((C * (NA * NB) ^ 2 * (C ^ 2 - s i₀ ^ 2 * (1 + C ^ 2)) : ℝ) : ℂ) := by
      intro NA NB
      simp only [Complex.star_def, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      linear_combination ((C : ℂ) * (s i₀ : ℂ) ^ 2 * ((NA : ℂ) * (NB : ℂ)) ^ 2) * Complex.I_sq
    rw [e, Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg (mul_pos hC (pow_pos (mul_pos hA hB) 2)) (sub_neg.mpr hs)

/-- **Above threshold, small times: not separable.** If one mode `i₀` has
`C² < s i₀ ² (1 + C²)` and dual vectors `q`, `r` isolate it, then every product state with
real non-zero amplitudes evolves into a matrix that is not separable for all `t` in some
interval `(0, ε)`. -/
theorem exists_forall_not_isSeparableMatrix [DecidableEq m] [DecidableEq n] (φA : m → ℝ)
    (φB : n → ℝ) (hC : 0 < C) (hs : C ^ 2 < s i₀ ^ 2 * (1 + C ^ 2)) (hq0 : ∑ a, q a = 0)
    (hr0 : ∑ b, r b = 0) (hq : ∀ i, ∑ a, q a * x i a = if i = i₀ then 1 else 0)
    (hr : ∀ i, ∑ b, r b * y i b = if i = i₀ then 1 else 0) {ψ : m → ℝ} {φ : n → ℝ}
    (hψ : ∀ a, ψ a ≠ 0) (hφ : ∀ b, φ b ≠ 0) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε →
      ¬ IsSeparableMatrix (evolve (prodState ψ φ) (gen C s x y φA φB) t) := by
  obtain ⟨ε, hε, H⟩ :=
    exists_forall_not_posSemidef_partialTranspose φA φB hC hs hq0 hr0 hq hr hψ hφ
  exact ⟨ε, hε, fun t ht htε =>
    not_isSeparableMatrix_of_not_posSemidef_partialTranspose (H t ht htε)⟩

end Dual

/-- **Both directions at the level of the partial-transpose test.** Suppose every mode has
dual vectors. Then a product state with real non-zero amplitudes keeps a positive semidefinite
partial transpose at all times `t ≥ 0` exactly when every mode is at or below threshold. -/
theorem partialTranspose_posSemidef_forall_iff [DecidableEq κ] [DecidableEq m] [DecidableEq n]
    {C : ℝ} {s : κ → ℝ} {x : κ → m → ℝ} {y : κ → n → ℝ} (φA : m → ℝ) (φB : n → ℝ) (hC : 0 < C)
    (hdual : ∀ i₀, ∃ (q : m → ℝ) (r : n → ℝ), ∑ a, q a = 0 ∧ ∑ b, r b = 0 ∧
      (∀ i, ∑ a, q a * x i a = if i = i₀ then 1 else 0) ∧
      (∀ i, ∑ b, r b * y i b = if i = i₀ then 1 else 0))
    {ψ : m → ℝ} {φ : n → ℝ} (hψ : ∀ a, ψ a ≠ 0) (hφ : ∀ b, φ b ≠ 0) :
    (∀ t : ℝ, 0 ≤ t →
        (partialTranspose (evolve (prodState ψ φ) (gen C s x y φA φB) t)).PosSemidef) ↔
      ∀ i, s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2 := by
  constructor
  · intro h i₀
    by_contra hc
    obtain ⟨q, r, hq0, hr0, hq, hr⟩ := hdual i₀
    obtain ⟨ε, hε, H⟩ := exists_forall_not_posSemidef_partialTranspose φA φB hC
      (not_le.mp hc) hq0 hr0 hq hr hψ hφ
    exact H (ε / 2) (by positivity) (by linarith) (h (ε / 2) (by positivity))
  · intro h t ht
    exact partialTranspose_evolve_posSemidef x y φA φB hC.le h ht
      (prodState_isSeparable ψ φ).partialTranspose_posSemidef

/-- Under the same hypotheses: if the evolved product state is separable at all times
`t ≥ 0`, every mode is at or below threshold. (The converse is not proved here: this file
shows only the positive partial transpose below threshold. `SeparableBelow` shows that the
state is then a limit of separable matrices.) -/
theorem threshold_of_forall_isSeparableMatrix [DecidableEq κ] [DecidableEq m] [DecidableEq n]
    {C : ℝ} {s : κ → ℝ} {x : κ → m → ℝ} {y : κ → n → ℝ} (φA : m → ℝ) (φB : n → ℝ) (hC : 0 < C)
    (hdual : ∀ i₀, ∃ (q : m → ℝ) (r : n → ℝ), ∑ a, q a = 0 ∧ ∑ b, r b = 0 ∧
      (∀ i, ∑ a, q a * x i a = if i = i₀ then 1 else 0) ∧
      (∀ i, ∑ b, r b * y i b = if i = i₀ then 1 else 0))
    {ψ : m → ℝ} {φ : n → ℝ} (hψ : ∀ a, ψ a ≠ 0) (hφ : ∀ b, φ b ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → IsSeparableMatrix (evolve (prodState ψ φ) (gen C s x y φA φB) t)) :
    ∀ i, s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2 :=
  (partialTranspose_posSemidef_forall_iff φA φB hC hdual hψ hφ).mp fun t ht =>
    (h t ht).partialTranspose_posSemidef

/-- Control: two branches per body, one mode, coordinates `±1/2`, equal amplitudes `1/2`, no
local phases. The dual vectors are `(1, -1)`. Above threshold the state is not separable for
small `t > 0`. -/
theorem twoBranch_control {C s : ℝ} (hC : 0 < C) (hs : C ^ 2 < s ^ 2 * (1 + C ^ 2)) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → ¬ IsSeparableMatrix
      (evolve (prodState (fun _ : Fin 2 => 1 / 2) (fun _ : Fin 2 => 1 / 2))
        (gen (κ := Unit) C (fun _ => s) (fun _ a => if a = 0 then 1 / 2 else -1 / 2)
          (fun _ b => if b = 0 then 1 / 2 else -1 / 2) 0 0) t) := by
  refine exists_forall_not_isSeparableMatrix (i₀ := ()) (q := fun a => if a = 0 then 1 else -1)
    (r := fun b => if b = 0 then 1 else -1) 0 0 hC hs ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · intro i; simp [Fin.sum_univ_two]; norm_num
  · intro i; simp [Fin.sum_univ_two]; norm_num
  · intro a; norm_num
  · intro b; norm_num

end GeneralBranch

#print axioms GeneralBranch.bilin_partialTranspose_gen
#print axioms GeneralBranch.quadForm_zero
#print axioms GeneralBranch.quadForm_first
#print axioms GeneralBranch.exists_forall_not_posSemidef_partialTranspose
#print axioms GeneralBranch.exists_forall_not_isSeparableMatrix
#print axioms GeneralBranch.partialTranspose_posSemidef_forall_iff
#print axioms GeneralBranch.threshold_of_forall_isSeparableMatrix
#print axioms GeneralBranch.twoBranch_control
