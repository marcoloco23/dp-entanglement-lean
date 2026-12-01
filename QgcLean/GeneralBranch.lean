import QgcLean.SinglePair

/-!
# General finite branch sets below threshold: the positive partial transpose is preserved

Body `A` has branches `a : m`, body `B` has branches `b : n`, and there are finitely many modes
`i : κ` (the canonical pairs). Taken as given data, not derived: real coordinates `x i a`,
`y i b`, real numbers `s i` (the singular values), a real `C` (the noise strength) and real
local phase functions `φA a`, `φB b`. The generator is

  `Λ(ab, a'b') = ∑ i, [ i s_i (x_i a · y_i b − x_i a' · y_i b') − (C/2) (x_i a − x_i a')²`
  `               − (C/2) (y_i b − y_i b')² − C s_i (x_i a − x_i a') (y_i b − y_i b') ]`
  `               + i (φA a − φA a') + i (φB b − φB b')`,

a sum over modes of `SinglePair.gen` with `γA = γB = C`, `c = C s_i`, `ω = s_i`, plus local
phases (`gen`, written out in `gen_apply`). This is the form of the paper's
Eq. (10), the decomposition into pairs.

Proved here, in plain words (`m`, `n`, `κ` finite, `C ≥ 0`, `t ≥ 0`):

* a finite entrywise product of positive semidefinite matrices is positive semidefinite
  (`posSemidef_prod`), by induction from the Schur product theorem;
* the multiplier `exp (t Λ)` is, entry by entry, the product over modes of the single-pair
  multipliers times a rank-one phase factor `d(ab) · conj d(a'b')` (`exp_gen`); the same holds
  after partial transposition, with a different rank-one phase factor, because the phases are
  local (`exp_gen_partialTranspose`);
* hence, if every mode satisfies `s_i² (1 + C²) ≤ C²`, the multiplier and its partial transpose
  are positive semidefinite (`multiplier_posSemidef`, `partialTranspose_multiplier_posSemidef`),
  and the evolution maps positive semidefinite matrices to positive semidefinite matrices
  (`evolve_posSemidef`) and matrices with a positive semidefinite partial transpose to matrices
  with a positive semidefinite partial transpose (`partialTranspose_evolve_posSemidef`,
  `ppt_preserved`);
* control: with one mode and no phases the generator is `SinglePair.gen` (`gen_unit`) and the
  statement reduces to `SinglePair.ppt_preserved_paper` (`ppt_preserved_unit`).

Not proved here:

* separability below threshold. A positive partial transpose is weaker than separability
  beyond dimensions `2 × 2` and `2 × 3`; the Gaussian-average representation that gives a
  separable operation is not formalised. `SeparableBelow` proves that below threshold the
  evolved matrix is a limit of separable matrices;
* that the paper's generator has this form. That is proved in `CanonicalCoordinates` for
  branch vectors in an abstract inner product space; nothing in this file uses orthonormality
  or `s_i ≤ 1`.
-/

open scoped ComplexOrder
open Matrix

namespace GeneralBranch

variable {ι m n κ : Type*}

/-- The generator for general finite branch sets in canonical coordinates. -/
noncomputable def gen [Fintype κ] (C : ℝ) (s : κ → ℝ) (x : κ → m → ℝ) (y : κ → n → ℝ)
    (φA : m → ℝ) (φB : n → ℝ) : Matrix (m × n) (m × n) ℂ :=
  of fun p q => ∑ i, SinglePair.gen C C (C * s i) (s i) (x i) (y i) p q +
    Complex.I * ((φA p.1 - φA q.1 : ℝ) : ℂ) + Complex.I * ((φB p.2 - φB q.2 : ℝ) : ℂ)

/-- The generator written out. -/
theorem gen_apply [Fintype κ] (C : ℝ) (s : κ → ℝ) (x : κ → m → ℝ) (y : κ → n → ℝ)
    (φA : m → ℝ) (φB : n → ℝ) (a a' : m) (b b' : n) :
    gen C s x y φA φB (a, b) (a', b') =
      ∑ i, (Complex.I * ((s i * (x i a * y i b - x i a' * y i b') : ℝ) : ℂ) -
        ((C / 2 * (x i a - x i a') ^ 2 + C / 2 * (y i b - y i b') ^ 2 +
          C * s i * (x i a - x i a') * (y i b - y i b') : ℝ) : ℂ)) +
      Complex.I * ((φA a - φA a' : ℝ) : ℂ) + Complex.I * ((φB b - φB b' : ℝ) : ℂ) := by
  simp only [gen, SinglePair.gen, of_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- A finite entrywise product of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_prod [Finite ι] (S : Finset κ) (K : κ → Matrix ι ι ℂ)
    (hK : ∀ i ∈ S, (K i).PosSemidef) :
    (of fun p q => ∏ i ∈ S, K i p q : Matrix ι ι ℂ).PosSemidef := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    convert posSemidef_vecMulVec_self_star (1 : ι → ℂ) using 1
    ext p q
    simp [vecMulVec_apply]
  | insert a S ha ih =>
    convert (hK a (Finset.mem_insert_self a S)).hadamard
      (ih fun i hi => hK i (Finset.mem_insert_of_mem hi)) using 1
    ext p q
    simp [Finset.prod_insert ha]

variable [Fintype κ]

/-- The multiplier `exp (t Λ)` factorises. -/
theorem exp_gen (C : ℝ) (s : κ → ℝ) (x : κ → m → ℝ) (y : κ → n → ℝ) (φA : m → ℝ) (φB : n → ℝ)
    (t : ℝ) (p q : m × n) :
    Complex.exp (t * gen C s x y φA φB p q) =
      (∏ i, Complex.exp (t * SinglePair.gen C C (C * s i) (s i) (x i) (y i) p q)) *
        (Complex.exp (Complex.I * ((t * (φA p.1 + φB p.2) : ℝ) : ℂ)) *
          star (Complex.exp (Complex.I * ((t * (φA q.1 + φB q.2) : ℝ) : ℂ)))) := by
  rw [← Complex.exp_sum, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  simp only [gen, of_apply, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Finset.mul_sum]
  push_cast
  ring

theorem exp_gen_partialTranspose (C : ℝ) (s : κ → ℝ) (x : κ → m → ℝ) (y : κ → n → ℝ)
    (φA : m → ℝ) (φB : n → ℝ) (t : ℝ) (p q : m × n) :
    partialTranspose (of fun p q => Complex.exp (t * gen C s x y φA φB p q)) p q =
      (∏ i, partialTranspose (of fun p q =>
        Complex.exp (t * SinglePair.gen C C (C * s i) (s i) (x i) (y i) p q)) p q) *
        (Complex.exp (Complex.I * ((t * (φA p.1 - φB p.2) : ℝ) : ℂ)) *
          star (Complex.exp (Complex.I * ((t * (φA q.1 - φB q.2) : ℝ) : ℂ)))) := by
  simp only [partialTranspose, of_apply]
  rw [← Complex.exp_sum, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  simp only [gen, of_apply, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Finset.mul_sum]
  push_cast
  ring

variable [Fintype m] [Fintype n]

/-- Below threshold the multiplier matrix `exp (t Λ)` is positive semidefinite. -/
theorem multiplier_posSemidef {C : ℝ} {s : κ → ℝ} (x : κ → m → ℝ) (y : κ → n → ℝ)
    (φA : m → ℝ) (φB : n → ℝ) (hC : 0 ≤ C) (hs : ∀ i, s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ}
    (ht : 0 ≤ t) : (of fun p q => Complex.exp (t * gen C s x y φA φB p q)).PosSemidef := by
  have h1 : ∀ i, (C * s i) ^ 2 ≤ C * C := fun i => by nlinarith [hs i, sq_nonneg (s i)]
  convert (posSemidef_prod Finset.univ _ fun i _ =>
    SinglePair.multiplier_posSemidef (s i) (x i) (y i) hC hC (h1 i) ht).hadamard
    (posSemidef_vecMulVec_self_star fun p : m × n =>
      Complex.exp (Complex.I * ((t * (φA p.1 + φB p.2) : ℝ) : ℂ))) using 1
  ext p q
  simp only [of_apply, hadamard_apply, vecMulVec_apply, Pi.star_apply, exp_gen]

/-- Below threshold the partial transpose of the multiplier matrix `exp (t Λ)` is positive
semidefinite. -/
theorem partialTranspose_multiplier_posSemidef {C : ℝ} {s : κ → ℝ} (x : κ → m → ℝ)
    (y : κ → n → ℝ) (φA : m → ℝ) (φB : n → ℝ) (hC : 0 ≤ C)
    (hs : ∀ i, s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    (partialTranspose (of fun p q => Complex.exp (t * gen C s x y φA φB p q))).PosSemidef := by
  have h2 : ∀ i, (C * s i) ^ 2 + s i ^ 2 ≤ C * C := fun i => by nlinarith [hs i]
  convert (posSemidef_prod Finset.univ _ fun i _ =>
    SinglePair.partialTranspose_multiplier_posSemidef (x i) (y i) hC hC (h2 i) ht).hadamard
    (posSemidef_vecMulVec_self_star fun p : m × n =>
      Complex.exp (Complex.I * ((t * (φA p.1 - φB p.2) : ℝ) : ℂ))) using 1
  ext p q
  rw [exp_gen_partialTranspose]
  simp only [of_apply, hadamard_apply, vecMulVec_apply, Pi.star_apply]

/-- Below threshold the evolution keeps positive semidefinite matrices positive semidefinite. -/
theorem evolve_posSemidef {C : ℝ} {s : κ → ℝ} (x : κ → m → ℝ) (y : κ → n → ℝ) (φA : m → ℝ)
    (φB : n → ℝ) (hC : 0 ≤ C) (hs : ∀ i, s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ} (ht : 0 ≤ t)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) :
    (evolve ρ (gen C s x y φA φB) t).PosSemidef :=
  hρ.hadamard (multiplier_posSemidef x y φA φB hC hs ht)

/-- **Positive partial transpose is preserved below threshold, general branch sets.** If every
mode satisfies `s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2`, then for `t ≥ 0` a matrix with a positive
semidefinite partial transpose evolves into one with a positive semidefinite partial
transpose. -/
theorem partialTranspose_evolve_posSemidef {C : ℝ} {s : κ → ℝ} (x : κ → m → ℝ)
    (y : κ → n → ℝ) (φA : m → ℝ) (φB : n → ℝ) (hC : 0 ≤ C)
    (hs : ∀ i, s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ} (ht : 0 ≤ t)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : (partialTranspose ρ).PosSemidef) :
    (partialTranspose (evolve ρ (gen C s x y φA φB) t)).PosSemidef :=
  hρ.hadamard (partialTranspose_multiplier_posSemidef x y φA φB hC hs ht)

/-- Both properties together. -/
theorem ppt_preserved {C : ℝ} {s : κ → ℝ} (x : κ → m → ℝ) (y : κ → n → ℝ) (φA : m → ℝ)
    (φB : n → ℝ) (hC : 0 ≤ C) (hs : ∀ i, s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ} (ht : 0 ≤ t)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef)
    (hρT : (partialTranspose ρ).PosSemidef) :
    (evolve ρ (gen C s x y φA φB) t).PosSemidef ∧
      (partialTranspose (evolve ρ (gen C s x y φA φB) t)).PosSemidef :=
  ⟨evolve_posSemidef x y φA φB hC hs ht hρ,
    partialTranspose_evolve_posSemidef x y φA φB hC hs ht hρT⟩

omit [Fintype m] [Fintype n] in
/-- Control: with one mode and no local phases the generator is the single-pair generator of
the paper. -/
theorem gen_unit (C s : ℝ) (u : m → ℝ) (v : n → ℝ) :
    gen (κ := Unit) C (fun _ => s) (fun _ => u) (fun _ => v) 0 0 =
      SinglePair.gen C C (C * s) s u v := by
  ext p q
  simp [gen]

/-- Control: at one mode the general statement gives back `SinglePair.ppt_preserved_paper`. -/
theorem ppt_preserved_unit {C s : ℝ} (u : m → ℝ) (v : n → ℝ) (hC : 0 ≤ C)
    (hs : s ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ} (ht : 0 ≤ t)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef)
    (hρT : (partialTranspose ρ).PosSemidef) :
    (evolve ρ (SinglePair.gen C C (C * s) s u v) t).PosSemidef ∧
      (partialTranspose (evolve ρ (SinglePair.gen C C (C * s) s u v) t)).PosSemidef := by
  rw [← gen_unit]
  exact ppt_preserved _ _ 0 0 hC (fun _ => hs) ht hρ hρT

end GeneralBranch

#print axioms GeneralBranch.posSemidef_prod
#print axioms GeneralBranch.multiplier_posSemidef
#print axioms GeneralBranch.partialTranspose_multiplier_posSemidef
#print axioms GeneralBranch.evolve_posSemidef
#print axioms GeneralBranch.partialTranspose_evolve_posSemidef
#print axioms GeneralBranch.ppt_preserved
#print axioms GeneralBranch.ppt_preserved_unit
