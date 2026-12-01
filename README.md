# Entanglement criterion for the Diósi–Penrose model: Lean 4 formalisation

Lean 4 / Mathlib proofs accompanying the paper "Entanglement from the Diósi–Penrose Model: An Exact
Criterion, and Why It Stays Small at Any Distance" (Marc Sperzel, hexagon:2611.00327,
https://hexagonmath.org/abs/2611.00327). The Lean library is named `QgcLean`.

**Main theorem** (`Canonical.isSeparable_forall_iff`, in `QgcLean/CanonicalCoordinates.lean`): for branch
vectors in a finite-dimensional real inner product space and `C > 0`, every separable matrix stays separable
at all times `t ≥ 0` under the paper's generator if and only if `⟪u, v⟫² (1 + C²) ≤ C² ‖u‖² ‖v‖²` for all
`u`, `v` in the two difference spaces.

**How it was made.** The proofs were written with substantial assistance from AI systems, under the author's
direction. Their correctness does not rest on that: every statement is checked by the Lean kernel, with no
`sorry` and only the three standard axioms. What the formalisation does not cover is listed below.

Licence: Apache 2.0.


A Lean 4 formalisation pilot. It checks, with the Lean compiler as the only judge, the argument
behind the entanglement criterion of the paper "Entanglement from the Diósi–Penrose Model: An Exact
Criterion, and Why It Stays Small at Any Distance" (M. Sperzel, hexagon:2611.00327):
partial transposition, the Peres direction (separable implies positive partial transpose), the
Schur-product step (entrywise multiplication by `exp (t * Λ)` preserves positivity when `Λ` is
positive semidefinite), the first-order lemma behind the "does entangle" direction with its
two-branch instance, both directions for general finite branch sets in canonical coordinates,
closedness of the set of separable matrices, the existence of the canonical coordinates (the
singular value decomposition of the cross form), and the reduction of complex amplitudes to
real ones.

Scope: the criterion (Theorem "Entanglement criterion" of the paper) is formalised for finite
branch sets in this form: the branch densities are vectors `gA a`, `gB b` of an abstract
finite-dimensional real inner product space, the generator is the paper's Eq. (Lambda), and the
threshold is the inequality `⟪u, v⟫² (1 + C²) ≤ C² ‖u‖² ‖v‖²` on the two difference spaces
(`Canonical.prodState_isSeparable_forall_iff`, `Canonical.isSeparable_forall_iff`). The Coulomb
form and its kernels, `ρ_max` as a number, the rate formula and wavefunctions are not covered.
What is and is not covered is listed under "Proved statements" and "Not yet formalised".

A statement counts only if `lake build` succeeds with no `sorry`, no `admit`, no new `axiom`,
and `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`. Each file ends with
`#print axioms` lines for its main theorems, so the build log carries the evidence.

## Build

With `elan` installed, from this directory:

```bash
lake exe cache get   # prebuilt Mathlib for the pinned revision
lake build
```

The build needs about 4 GB of memory; the heaviest files peak near 3.5 GB each.

A single file: replace `lake build` by `lake env lean QgcLean/<File>.lean`.

Lake compiles independent files side by side. `SinglePair` imports `TwoBranch` only to keep
those two from being compiled together (side by side they need close to 6 GB). `GeneralBranch` imports `SinglePair`, `GeneralBranchEntangle` imports `GeneralBranch`,
`SeparableLimit` imports `GeneralBranchEntangle`, `SeparableBelow` imports `SeparableLimit`,
`SeparableClosed` imports `SeparableBelow`, `ComplexAmplitudes` imports `SeparableClosed` and
`CanonicalCoordinates` imports `ComplexAmplitudes`, so the heavy files form one chain.

Do not run `lake update`. Files import the specific Mathlib modules they need, never
`import Mathlib`.

## Pinned versions

- Lean: `leanprover/lean4:v4.35.0` (`lean-toolchain`)
- Mathlib: tag `v4.35.0` (`lakefile.toml`, `lake-manifest.json`), prebuilt cache

## Proved statements

All matrices are over `ℂ` unless stated; `m`, `n`, `ι` are index types; `⊗ₖ` is the Kronecker
product, `⊙` the entrywise (Hadamard) product.

`QgcLean/PartialTranspose.lean`

| Statement | Lean name |
|---|---|
| Definition: transpose on the second factor, `(partialTranspose ρ) (a,b) (a',b') = ρ (a,b') (a',b)` | `Matrix.partialTranspose`, `Matrix.partialTranspose_apply` |
| It respects zero, sums, differences, negation, scalar multiples | `Matrix.partialTranspose_zero`, `_add`, `_sub`, `_neg`, `_smul` |
| It is a `ℂ`-linear map and respects finite sums | `Matrix.partialTransposeLin`, `Matrix.partialTranspose_sum` |
| Applying it twice gives the matrix back | `Matrix.partialTranspose_partialTranspose`, `Matrix.partialTranspose_involutive` |
| `partialTranspose (A ⊗ₖ B) = A ⊗ₖ Bᵀ` | `Matrix.partialTranspose_kronecker` |
| It commutes with the conjugate transpose and keeps Hermitian matrices Hermitian | `Matrix.partialTranspose_conjTranspose`, `Matrix.IsHermitian.partialTranspose` |

`QgcLean/Separable.lean`

| Statement | Lean name |
|---|---|
| Definition: `ρ = ∑ i, p i • (A i ⊗ₖ B i)` with `p i ≥ 0` real, `A i`, `B i` positive semidefinite, `i : Fin k` (no trace normalisation: the separable cone) | `Matrix.IsSeparableMatrix` |
| A Kronecker product of positive semidefinite matrices is separable | `Matrix.IsSeparableMatrix.kronecker` |
| A separable matrix is positive semidefinite | `Matrix.IsSeparableMatrix.posSemidef` |
| The partial transpose of a separable matrix is separable | `Matrix.IsSeparableMatrix.partialTranspose` |
| Peres direction: a separable matrix has a positive semidefinite partial transpose | `Matrix.IsSeparableMatrix.partialTranspose_posSemidef` |
| Contrapositive: a partial transpose that is not positive semidefinite rules out separability | `Matrix.not_isSeparableMatrix_of_not_posSemidef_partialTranspose` |

`QgcLean/HadamardEvolution.lean` (over `𝕜`, which is `ℝ` or `ℂ`; `ι` finite)

| Statement | Lean name |
|---|---|
| Entrywise powers of a positive semidefinite matrix are positive semidefinite | `Matrix.PosSemidef.hadamardPow` |
| The quadratic form of the entrywise exponential is the exponential series of the quadratic forms of the entrywise powers | `Matrix.hasSum_dotProduct_entrywiseExp` |
| The entrywise exponential of a positive semidefinite matrix is positive semidefinite (full limit, not only partial sums) | `Matrix.PosSemidef.entrywiseExp` |
| The same with `Real.exp` for a real symmetric kernel, and with `Complex.exp` for a complex Hermitian one | `Matrix.PosSemidef.entrywise_real_exp`, `Matrix.PosSemidef.entrywise_complex_exp` |
| Entrywise multiplication by a positive semidefinite multiplier preserves positivity | `Matrix.PosSemidef.hadamard_multiplier` |
| For `ρ`, `Λ` positive semidefinite and `t ≥ 0`, the matrix `ρ i j * exp (t * Λ i j)` is positive semidefinite | `Matrix.PosSemidef.hadamard_exp_evolution` |

`QgcLean/FirstOrder.lean` (`ι`, `m`, `n` finite; no hypothesis on `ρ`, `Λ` beyond those stated)

| Statement | Lean name |
|---|---|
| Definition: entrywise evolution `evolve ρ Λ t i j = ρ i j * exp (t * Λ i j)`, `t` real; `evolve ρ Λ 0 = ρ` | `Matrix.evolve`, `Matrix.evolve_apply`, `Matrix.evolve_zero` |
| The quadratic form `t ↦ star χ ⬝ᵥ (evolve ρ Λ t *ᵥ χ)` has derivative `star χ ⬝ᵥ ((ρ ⊙ Λ) *ᵥ χ)` at `t = 0` | `Matrix.hasDerivAt_quadForm_evolve` |
| A real function with `g 0 = 0` and negative derivative at `0` is negative on some `(0, ε)` | `Matrix.exists_forall_neg_of_hasDerivAt_neg` |
| If `re (χ† ρ χ) = 0` and `re (χ† (ρ ⊙ Λ) χ) < 0`, the evolved matrix is not positive semidefinite for all `t` in some `(0, ε)` | `Matrix.exists_forall_not_posSemidef_evolve` |
| The partial transpose commutes with the entrywise evolution and the entrywise product | `Matrix.partialTranspose_evolve`, `Matrix.partialTranspose_hadamard` |
| If `re (χ† ρᵀ² χ) = 0` and `re (χ† (ρ ⊙ Λ)ᵀ² χ) < 0` (`ᵀ²` the partial transpose), the partial transpose of the evolved matrix is not positive semidefinite for all `t` in some `(0, ε)` | `Matrix.exists_forall_not_posSemidef_partialTranspose_evolve` |
| Under the same two conditions the evolved matrix is not separable for all `t` in some `(0, ε)` | `Matrix.exists_forall_not_isSeparableMatrix_evolve` |

`QgcLean/TwoBranch.lean` (`m = n = Fin 2`; real parameters `C`, `DA`, `DB`, `F : Fin 2 → Fin 2 → ℝ`,
masses absorbed into `F`, `DA`, `DB`, and `G/ħ` into `t`; `ξ = F 0 0 + F 1 1 - F 0 1 - F 1 0`)

| Statement | Lean name |
|---|---|
| Definitions: the paper's generator `Λ(ab,a'b') = i (F a b - F a' b') - C (DA [a ≠ a'] + DB [b ≠ b'] + δ)`; the equal-weight product state (all entries `1/4`); the witness `χ(a,b) = (1 + C²) ξ s_a + 2 C DA (C + i) s_b`; the coefficient `2 C DA (1 + C²) (4 C² DA DB - (1 + C²) ξ²)` | `TwoBranch.gen`, `TwoBranch.rho0`, `TwoBranch.witness`, `TwoBranch.coeff` |
| The generator is Hermitian with zero diagonal; the initial matrix is separable | `TwoBranch.gen_conj`, `TwoBranch.gen_diag`, `TwoBranch.rho0_isSeparable` |
| The witness has zero expectation in the partial transpose of the initial matrix | `TwoBranch.quadForm_zero` |
| Its first-order coefficient equals `coeff` (a real number) | `TwoBranch.quadForm_first` |
| For `C > 0`, `DA > 0`: `coeff < 0 ↔ 4 C² DA DB < (1 + C²) ξ²` | `TwoBranch.coeff_neg_iff` |
| For `C, DA, DB > 0`: `4 C² DA DB < (1 + C²) ξ² ↔ C / √(1 + C²) < \|ξ\| / (2 √(DA DB))`, the paper's two-branch condition `s > s_th` | `TwoBranch.entangling_iff_paper` |
| Under the condition the evolved state is not separable for all `t` in some `(0, ε)` | `TwoBranch.exists_forall_not_isSeparableMatrix`, `TwoBranch.exists_forall_not_isSeparableMatrix_of_paper` |

`QgcLean/SinglePair.lean` (`m`, `n` finite; real coordinates `u : m → ℝ`, `v : n → ℝ`; the
single-pair form of the generator is a definition here, not derived from the paper's generator)

| Statement | Lean name |
|---|---|
| Definition: `Λ(ab,a'b') = i ω (u v - u' v') - ½ (γA (u - u')² + γB (v - v')² + 2 c (u - u')(v - v'))` | `SinglePair.gen` |
| The Hermitian form `γA U U' + z U V' + conj z V U' + γB V V'` is a positive semidefinite kernel when `γA, γB ≥ 0`, `\|z\|² ≤ γA γB` | `SinglePair.form`, `SinglePair.posSemidef_form` |
| For `γA, γB ≥ 0`, `c² ≤ γA γB`, `t ≥ 0`: the multiplier `exp (t Λ)` is positive semidefinite, and the evolution keeps positive semidefinite matrices positive semidefinite | `SinglePair.multiplier_posSemidef`, `SinglePair.evolve_posSemidef` |
| For `γA, γB ≥ 0`, `c² + ω² ≤ γA γB`, `t ≥ 0`: the partial transpose of the multiplier is positive semidefinite, and the evolution keeps a positive semidefinite partial transpose positive semidefinite | `SinglePair.partialTranspose_multiplier_posSemidef`, `SinglePair.partialTranspose_evolve_posSemidef` |
| The paper's pair (`γA = γB = C`, `c = C s`, `ω = s`): for `C ≥ 0`, `s² (1 + C²) ≤ C²`, both properties are preserved | `SinglePair.ppt_preserved_paper` |

`QgcLean/GeneralBranch.lean` (`m`, `n`, `κ` finite; given data: real coordinates `x : κ → m → ℝ`,
`y : κ → n → ℝ`, reals `s : κ → ℝ`, `C`, local phases `φA : m → ℝ`, `φB : n → ℝ`; the generator
is a definition here, not derived from the paper's generator)

| Statement | Lean name |
|---|---|
| Definition: `Λ = ∑ i, SinglePair.gen C C (C s_i) s_i (x i) (y i) + i (φA a - φA a') + i (φB b - φB b')`, and the same written out | `GeneralBranch.gen`, `GeneralBranch.gen_apply` |
| A finite entrywise product of positive semidefinite matrices is positive semidefinite | `GeneralBranch.posSemidef_prod` |
| `exp (t Λ)` is entrywise the product over modes of the single-pair multipliers times a rank-one phase factor; the same after partial transposition | `GeneralBranch.exp_gen`, `GeneralBranch.exp_gen_partialTranspose` |
| For `C ≥ 0`, `s_i² (1 + C²) ≤ C²` for every `i`, `t ≥ 0`: the multiplier and its partial transpose are positive semidefinite | `GeneralBranch.multiplier_posSemidef`, `GeneralBranch.partialTranspose_multiplier_posSemidef` |
| Under the same conditions the evolution keeps positive semidefinite matrices positive semidefinite, and keeps a positive semidefinite partial transpose positive semidefinite | `GeneralBranch.evolve_posSemidef`, `GeneralBranch.partialTranspose_evolve_posSemidef`, `GeneralBranch.ppt_preserved` |
| Control: at `κ = Unit` with zero phases the generator is `SinglePair.gen C C (C s) s u v` and the statement is `SinglePair.ppt_preserved_paper` | `GeneralBranch.gen_unit`, `GeneralBranch.ppt_preserved_unit` |

`QgcLean/GeneralBranchEntangle.lean` (same data; in addition a mode `i₀` and "dual" real vectors
`q : m → ℝ`, `r : n → ℝ` with `∑ q = 0`, `∑ r = 0`, `∑ a, q a * x i a = [i = i₀]`,
`∑ b, r b * y i b = [i = i₀]`, taken as hypotheses; real amplitudes `ψ : m → ℝ`, `φ : n → ℝ`,
all non-zero)

| Statement | Lean name |
|---|---|
| Definitions: the product state `(ψ ψ†) ⊗ₖ (φ φ†)`; the test vector `χ = α ψ ⊗ (r/φ) + β (q/ψ) ⊗ φ` | `GeneralBranch.prodState`, `GeneralBranch.chi` |
| The product state is separable | `GeneralBranch.prodState_isSeparable` |
| On two vectors with zero sum the bilinear form of the partially transposed generator is a sum over modes of products of the moments `∑ w x_i`, `∑ w y_i`; local phases drop out | `GeneralBranch.bilin_decomp`, `GeneralBranch.bilin_partialTranspose_gen` |
| The partial transpose of the product state has zero expectation in `χ` | `GeneralBranch.quadForm_zero` |
| The first-order coefficient of `χ` is the quadratic form of `[[C, -s(C + i)], [-s(C - i), C]]`, `s = s_{i₀}`, in `(α ∑ψ², β ∑φ²)` | `GeneralBranch.quadForm_first` |
| For `C > 0` and `C² < s_{i₀}² (1 + C²)`: the partial transpose of the evolved product state is not positive semidefinite, and the evolved state is not separable, for all `t` in some `(0, ε)` | `GeneralBranch.exists_forall_not_posSemidef_partialTranspose`, `GeneralBranch.exists_forall_not_isSeparableMatrix` |
| If every mode has dual vectors and `C > 0`: the evolved product state has a positive semidefinite partial transpose at all `t ≥ 0` if and only if `s_i² (1 + C²) ≤ C²` for every `i` | `GeneralBranch.partialTranspose_posSemidef_forall_iff` |
| Under the same hypotheses: separable at all `t ≥ 0` implies `s_i² (1 + C²) ≤ C²` for every `i` | `GeneralBranch.threshold_of_forall_isSeparableMatrix` |
| Control: two branches per body, one mode, coordinates `±1/2`, amplitudes `1/2` | `GeneralBranch.twoBranch_control` |

`QgcLean/SeparableLimit.lean` (`m`, `n` finite)

| Statement | Lean name |
|---|---|
| A sum `∑ i, p i • (A i ⊗ₖ B i)` over any finite index type, `p i ≥ 0`, `A i`, `B i` positive semidefinite, is separable | `Matrix.IsSeparableMatrix.of_sum` |
| The entrywise product of two separable matrices is separable; so are entrywise powers | `Matrix.IsSeparableMatrix.hadamard`, `Matrix.IsSeparableMatrix.hadamardPow` |
| A product of local rank-one factors `f a · conj (f a') · g b · conj (g b')` is separable; the all-ones matrix is separable | `Matrix.IsSeparableMatrix.rankOne`, `Matrix.IsSeparableMatrix.ones` |
| Definition: `ρ` is a limit of separable matrices when it lies in the closure of the set of separable matrices (product topology: convergence of every entry) | `Matrix.IsSeparableLimit` |
| Equivalent: some sequence of separable matrices converges to `ρ` entry by entry | `Matrix.isSeparableLimit_iff_seq`, `Matrix.IsSeparableLimit.of_tendsto` |
| A separable matrix is a limit of separable matrices | `Matrix.IsSeparableMatrix.isSeparableLimit` |
| A limit of separable matrices is positive semidefinite; its partial transpose is a limit of separable matrices and positive semidefinite | `Matrix.IsSeparableLimit.posSemidef`, `Matrix.IsSeparableLimit.partialTranspose`, `Matrix.IsSeparableLimit.partialTranspose_posSemidef` |
| The entrywise product of two limits of separable matrices is one (in particular the product with a separable matrix); so is a finite entrywise product | `Matrix.IsSeparableLimit.hadamard`, `Matrix.IsSeparableLimit.prod` |
| If `ρ` and the multiplier `exp (t Λ)` are limits of separable matrices, so is `evolve ρ Λ t` | `Matrix.IsSeparableLimit.evolve` |

`IsSeparableLimit` is the same as `IsSeparableMatrix` because the set of separable matrices is
closed; that is proved in `SeparableClosed` (`Matrix.isSeparableLimit_iff`), not in this file.

`QgcLean/SeparableBelow.lean` (`m`, `n`, `κ` finite; data as in `SinglePair` and `GeneralBranch`;
`r` real with `r² = 1 + C²`; `q = r u u' + r v v' + (i − C) u v + (−i − C) u' v' + C u v' + C u' v`
with `u = u a`, `u' = u a'`, `v = v b`, `v' = v b'`)

| Statement | Lean name |
|---|---|
| Definition: the equal-weight mixture of four product matrices, `M = ¼ ∑ (1 + c u)(1 + conj c · u')(1 + d v)(1 + conj d · v')` over `(c, d) = (±c₊, ±c₊), (±c₋, ∓c₋)`, `c± = η (1 + i (C ± r))` | `SeparableBelow.mixture`, `SeparableBelow.cAmp`, `SeparableBelow.dAmp` |
| The mixture is separable, for all parameter values | `SeparableBelow.mixture_isSeparable` |
| Entry by entry `M = 1 + η² · 2r · q + η⁴ · ρ · u u' v v'`, an exact identity, `ρ = ((1 + (C + r)²)² + (1 + (C − r)²)²)/2` | `SeparableBelow.mixture_apply`, `SeparableBelow.Qc`, `SeparableBelow.ρc` |
| The pair generator is `s q + (C − s r)(u u' + v v') − (C/2)(u² + u'² + v² + v'²)`, for every `r` | `SeparableBelow.gen_split` |
| `(1 + (a/N) q + (a/N)² w)^N → exp (a q)` | `SeparableBelow.tendsto_pow_exp` |
| For `s ≥ 0`, `t ≥ 0`, `r > 0`: the matrix `exp (t s q)` is a limit of separable matrices (entrywise `N`-th powers of the mixture at `η² = t s / (2 r N)`); no threshold condition | `SeparableBelow.expQ_isSeparableLimit` |
| The local factor `δ a · δ a' · exp (t k u u')`, `δ a = exp (−t C u²/2)`, is positive semidefinite for `k ≥ 0`, `t ≥ 0`; `exp (t Λ)` is `exp (t s q)` times the Kronecker product of two local factors with `k = C − s r` | `SeparableBelow.localFactor_posSemidef`, `SeparableBelow.multiplier_eq` |
| One pair, `C ≥ 0`, `s² (1 + C²) ≤ C²`, `t ≥ 0`, either sign of `s`: the multiplier `exp (t Λ)` is a limit of separable matrices | `SeparableBelow.pair_multiplier_isSeparableLimit` |
| Under the same conditions the evolution maps limits of separable matrices, in particular separable matrices, to limits of separable matrices | `SeparableBelow.pair_evolve_isSeparableLimit`, `SeparableBelow.pair_evolve_isSeparableLimit_of_separable` |
| The same for `GeneralBranch.gen` (any finite set of modes, local phases) when `s_i² (1 + C²) ≤ C²` for every `i` | `SeparableBelow.general_multiplier_isSeparableLimit`, `SeparableBelow.general_evolve_isSeparableLimit`, `SeparableBelow.general_evolve_isSeparableLimit_of_separable` |
| Control: with a mode above threshold (`C > 0`, dual vectors as in `GeneralBranchEntangle`) the evolved product state is not a limit of separable matrices for all `t` in some `(0, ε)` | `SeparableBelow.exists_forall_not_isSeparableLimit` |
| If every mode has dual vectors and `C > 0`: the evolved product state is a limit of separable matrices at all `t ≥ 0` if and only if `s_i² (1 + C²) ≤ C²` for every `i` | `SeparableBelow.isSeparableLimit_forall_iff` |

The threshold hypothesis is used in one place, `pair_multiplier_isSeparableLimit_of_nonneg`: it
gives `0 ≤ C − s √(1 + C²)`, the coefficient `k` of the local factor.

`QgcLean/SeparableClosed.lean` (`m`, `n`, `κ` finite; entrywise topology)

| Statement | Lean name |
|---|---|
| General lemma: for a compact set `H` and a continuous real `ℓ` with `ℓ (c • x) = c ℓ x` and `ℓ = 1` on `H`, the cone `{c • x : c ≥ 0, x ∈ H}` is closed | `isClosed_cone_of_isCompact` |
| Control: in the plane the compact set `{(t², t) : 0 ≤ t ≤ 1}`, which contains `0`, has a cone that is not closed | `not_isClosed_cone_control` |
| A positive semidefinite matrix of trace one has entries of absolute value at most one; such matrices form a compact set; so do Kronecker products of two of them | `Matrix.norm_apply_le_one_of_trace_eq_one`, `Matrix.isCompact_traceOnePSD`, `Matrix.isCompact_prodSet` |
| Definition: `hullSet`, the convex combinations of at most `d + 1` such products, `d` the real dimension of the matrix space; it is compact and its elements have trace one | `Matrix.hullSet`, `Matrix.isCompact_hullSet`, `Matrix.trace_eq_one_of_mem_hullSet` |
| For `m`, `n` non-empty: a matrix is separable if and only if it is `c • x`, `c ≥ 0`, `x` in `hullSet` (Carathéodory's theorem bounds the number of terms) | `Matrix.IsSeparableMatrix.exists_cone`, `Matrix.isSeparableMatrix_iff_cone` |
| The set of separable matrices is closed; a limit of separable matrices is separable | `Matrix.isClosed_setOf_isSeparableMatrix`, `Matrix.isSeparableLimit_iff` |
| Below threshold (`C ≥ 0`, `s_i² (1 + C²) ≤ C²` for every `i`, `t ≥ 0`) the evolution maps separable matrices to separable matrices: one pair, and `GeneralBranch.gen` | `SeparableBelow.pair_evolve_isSeparable`, `SeparableBelow.general_evolve_isSeparable` |
| If every mode has dual vectors and `C > 0`: the evolved product state (real non-zero amplitudes) is separable at all `t ≥ 0` if and only if `s_i² (1 + C²) ≤ C²` for every `i` | `SeparableBelow.isSeparableMatrix_forall_iff` |

The normalisation `ℓ = 1` on `H` is used once in `isClosed_cone_of_isCompact`, to read the
coefficient `c` off `c • x`; for matrices `ℓ` is the real part of the trace.

`QgcLean/ComplexAmplitudes.lean` (`m`, `n`, `κ` finite; complex amplitudes `ψ : m → ℂ`,
`φ : n → ℂ`, all non-zero; data and dual vectors as in `GeneralBranchEntangle`)

| Statement | Lean name |
|---|---|
| Definition: the product state `(ψ ψ†) ⊗ₖ (φ φ†)` with complex amplitudes; it is separable; for real amplitudes it is `prodState` | `GeneralBranch.prodStateC`, `GeneralBranch.prodStateC_isSeparable`, `GeneralBranch.prodStateC_ofReal` |
| There is a separable matrix `D` of local rank-one phases such that, for every generator and time, the evolved state with amplitudes `\|ψ\|`, `\|φ\|` is `D ⊙` the evolved state with amplitudes `ψ`, `φ` | `GeneralBranch.exists_phase`, `GeneralBranch.exists_phase_evolve_eq` |
| So separability, and a positive semidefinite partial transpose, pass from the complex-amplitude evolved state to the real-amplitude one | `GeneralBranch.isSeparableMatrix_evolve_norm`, `GeneralBranch.partialTranspose_posSemidef_evolve_norm` |
| For `C > 0` and one mode with `C² < s_{i₀}² (1 + C²)` and dual vectors: the partial transpose of the evolved state is not positive semidefinite, and the state is not separable, for all `t` in some `(0, ε)` | `GeneralBranch.exists_forall_not_posSemidef_partialTranspose_complex`, `GeneralBranch.exists_forall_not_isSeparableMatrix_complex` |
| If `C > 0` and every mode with `s_i ≠ 0` has dual vectors: the evolved state is separable at all `t ≥ 0` if and only if `s_i² (1 + C²) ≤ C²` for every `i` | `GeneralBranch.isSeparableMatrix_forall_iff_complex` |

`QgcLean/CanonicalCoordinates.lean` (`E` a finite-dimensional real inner product space, abstract;
`gA : m → E`, `gB : n → E` the branch vectors, masses absorbed; `m`, `n` finite; `a₀`, `b₀`
reference branches; `VA = diffSpace gA a₀`, `VB = diffSpace gB b₀`)

| Statement | Lean name |
|---|---|
| Principal vectors of two subspaces: from an orthonormal eigenbasis `e i` of `P_A P_B P_A` (spectral theorem), `s i = ‖P_B P_A e i‖` and `e' i = P_B P_A e i / s i`: `0 ≤ s i ≤ 1`, `e i ∈ VA` when `s i ≠ 0`, `e' i ∈ VB`, `⟪e' i, e' j⟫ = [i = j and s i ≠ 0]`, `⟪u, v⟫ = ∑ i, s i ⟪e i, u⟫ ⟪e' i, v⟫` on `VA × VB` | `Canonical.exists_principal` |
| The same completed by modes with `s = 0` that carry the rest of `VB` | `Canonical.exists_modes` |
| Definitions: the paper's generator `Λ(ab,a'b') = i (⟪gA a, gB b⟫ − ⟪gA a', gB b'⟫) − (C/2) ‖(gA a − gA a') + (gB b − gB b')‖²`; the span of the differences `g a − g a₀`, which contains every `g a − g a'` | `Canonical.paperGen`, `Canonical.diffSpace`, `Canonical.sub_mem_diffSpace` |
| A vector of `diffSpace` is a combination of the branch vectors with coefficients of zero sum | `Canonical.exists_dual` |
| Canonical coordinates exist: modes, `0 ≤ s k ≤ 1`, coordinates `x`, `y`, local phases with `paperGen C gA gB = GeneralBranch.gen C s x y φA φB` (diagonal `s`); dual vectors `q`, `r` for every mode with `s k ≠ 0`; every `s k ≠ 0` equals `⟪u, v⟫` for unit `u ∈ VA`, `v ∈ VB`; if `s k² ≤ θ` for all `k` then `⟪u, v⟫² ≤ θ ‖u‖² ‖v‖²` on `VA × VB` | `Canonical.exists_canonical_coordinates` |
| The threshold on every mode is the threshold on the two subspaces | `Canonical.threshold_iff` |
| Criterion, product states: for `C > 0` and complex non-zero amplitudes, the evolved product state is separable at all `t ≥ 0` if and only if `⟪u, v⟫² (1 + C²) ≤ C² ‖u‖² ‖v‖²` for all `u ∈ VA`, `v ∈ VB` | `Canonical.prodState_isSeparable_forall_iff` |
| Criterion, all initial matrices: for `C > 0`, every separable matrix stays separable at all `t ≥ 0` if and only if the same inequality holds | `Canonical.isSeparable_forall_iff` |
| Control: two branches per body on one line (`gA = gB = ±e/2`): for every `C > 0` some separable matrix does not stay separable | `Canonical.control_parallel` |

No spanning or non-degeneracy hypothesis on the branches is used: the dual vectors come from
`e i ∈ VA`, `e' i ∈ VB` and the definition of `diffSpace` as a span. The inequality on
`VA × VB` is `ρ_max ≤ C / √(1 + C²)` written without introducing `ρ_max`.

## Not yet formalised

- The identification of the abstract inner product space with the paper's: the smeared Coulomb
  form on mass densities, that it is an inner product, and its kernels. `CanonicalCoordinates`
  takes vectors in an abstract finite-dimensional real inner product space.
- `ρ_max` as a number (a supremum or an operator norm). The threshold is stated as an inequality
  for all `u`, `v` in the two difference spaces; the top singular value is shown to be attained
  by unit vectors and to bound `⟪u, v⟫`, but no supremum is formed.
- The paper's Gaussian-average representation of the multiplier. `SeparableBelow` replaces it
  by a four-outcome mixture and a limit; the two are not compared.
- Initial states that are not product states, above threshold. Below threshold every separable
  initial matrix is covered.
- The link between `TwoBranch` (generator in kernel values `F`, `DA`, `DB`, with the equivalence
  to the paper's `s > s_th`) and the general files (generator in canonical coordinates).
  Neither is derived from the other. The converse for `TwoBranch` in its own parametrisation,
  that below threshold the two-branch state stays separable, is also missing.
- The marginal reduction of the first-order coefficient to the numerator of the paper's rate
  formula, and the rate formula itself.
- The paper's kernels (Coulomb form, error function), the canonical correlation `ρ_max` as a
  supremum, and the two-branch geometry tables. In `TwoBranch` the kernel values `F a b`, `DA`,
  `DB` are free real parameters.
- The wavefunction (continuum) theorem of the paper's appendix.
- Anything beyond first order in `t`: the negative direction holds on some interval `(0, ε)`
  with no bound on `ε`.
