import QgcLean.SeparableBelow
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The set of separable matrices is closed

Proved here, in plain words (`m`, `n` finite, matrices over `ℂ` indexed by `m × n`, topology of
entrywise convergence):

* a general lemma (`isClosed_cone_of_isCompact`): if `H` is a compact set and `ℓ` is a
  continuous real function with `ℓ (c • x) = c ℓ x` that equals `1` on all of `H`, then the cone
  `{c • x | c ≥ 0, x ∈ H}` is closed. The normalisation `ℓ = 1` on `H` is used once: it gives
  `c = ℓ (c • x)`, so along a convergent sequence `c_k x_k` the coefficients `c_k` converge;
* control (`not_isClosed_cone_control`): without the normalisation the lemma is false. In the
  plane the compact set `{(t², t) | 0 ≤ t ≤ 1}` contains `0` and its cone is not closed;
* a positive semidefinite matrix of trace one has all entries of absolute value at most one
  (`norm_apply_le_one_of_trace_eq_one`), so the set of such matrices is compact
  (`isCompact_traceOnePSD`), and so is the set of Kronecker products of two of them
  (`isCompact_prodSet`);
* the set `hullSet` of convex combinations of at most `d + 1` such products, `d` the real
  dimension of the matrix space, is compact (`isCompact_hullSet`); every element has trace one
  (`trace_eq_one_of_mem_hullSet`);
* for `m`, `n` non-empty, a matrix is separable if and only if it is `c • x` with `c ≥ 0` and
  `x` in `hullSet` (`isSeparableMatrix_iff_cone`). The direction "only if" normalises each
  product term by its trace and then uses Carathéodory's theorem to bound the number of terms;
* hence the set of separable matrices is closed (`isClosed_setOf_isSeparableMatrix`; the linear
  function is the real part of the trace), and a limit of separable matrices is separable
  (`isSeparableLimit_iff`);
* the theorems of `SeparableBelow` restated with separability in place of "limit of separable
  matrices": below threshold the evolution maps separable matrices to separable matrices
  (`SeparableBelow.pair_evolve_isSeparable`, `SeparableBelow.general_evolve_isSeparable`), and
  for a product state with real non-zero amplitudes, with dual vectors for every mode and
  `C > 0`, separability at all `t ≥ 0` holds if and only if every mode satisfies
  `s i ² (1 + C²) ≤ C²` (`SeparableBelow.isSeparableMatrix_forall_iff`).

Assumed: nothing beyond the hypotheses stated in each theorem. The generator in this file is
the one in canonical coordinates (`GeneralBranch.gen`).

Not proved here: that `hullSet` equals the convex hull of the product set (only the inclusion
that is needed is used), and anything about trace-one normalised states as such.
-/

set_option linter.unusedSectionVars false

open scoped Kronecker ComplexOrder Topology
open Matrix Filter

/-- **A cone over a compact normalised set is closed.** `ℓ` plays the role of the trace. -/
theorem isClosed_cone_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [FirstCountableTopology E] [T2Space E] [ContinuousSMul ℝ E]
    {H : Set E} (hH : IsCompact H) (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    (hsmul : ∀ (c : ℝ) (x : E), ℓ (c • x) = c * ℓ x) (h1 : ∀ x ∈ H, ℓ x = 1) :
    IsClosed {σ : E | ∃ c : ℝ, 0 ≤ c ∧ ∃ x ∈ H, σ = c • x} := by
  refine IsSeqClosed.isClosed fun u σ hu hlim => ?_
  choose c hc x hx hux using hu
  obtain ⟨x₀, hx₀, φ, hφ, hxlim⟩ := hH.tendsto_subseq hx
  -- the normalisation: the coefficient is read off by `ℓ`
  have hcl : ∀ k, ℓ (u k) = c k := fun k => by rw [hux k, hsmul, h1 _ (hx k), mul_one]
  have hc_lim : Tendsto c atTop (𝓝 (ℓ σ)) :=
    ((hℓ.tendsto σ).comp hlim).congr hcl
  have h2 : Tendsto (fun k => u (φ k)) atTop (𝓝 (ℓ σ • x₀)) :=
    ((hc_lim.comp hφ.tendsto_atTop).smul hxlim).congr fun k => (hux (φ k)).symm
  exact ⟨ℓ σ, ge_of_tendsto' hc_lim hc, x₀, hx₀,
    tendsto_nhds_unique (hlim.comp hφ.tendsto_atTop) h2⟩

/-- **Control.** Without the normalisation the cone lemma fails: in the plane the compact set
`{(t², t) | 0 ≤ t ≤ 1}` contains the origin, and the cone over it is not closed (it contains
`(t, 1)` for `0 < t ≤ 1` but not `(0, 1)`). -/
theorem not_isClosed_cone_control :
    IsCompact ((fun t : ℝ => ((t ^ 2, t) : ℝ × ℝ)) '' Set.Icc 0 1) ∧
      ¬ IsClosed {σ : ℝ × ℝ | ∃ c : ℝ, 0 ≤ c ∧
        ∃ x ∈ (fun t : ℝ => ((t ^ 2, t) : ℝ × ℝ)) '' Set.Icc 0 1, σ = c • x} := by
  refine ⟨isCompact_Icc.image (by fun_prop), fun hcl => ?_⟩
  have hmem : ((0, 1) : ℝ × ℝ) ∈ {σ : ℝ × ℝ | ∃ c : ℝ, 0 ≤ c ∧
      ∃ x ∈ (fun t : ℝ => ((t ^ 2, t) : ℝ × ℝ)) '' Set.Icc 0 1, σ = c • x} := by
    refine hcl.mem_of_tendsto (f := fun k : ℕ => ((1 / ((k : ℝ) + 1), 1) : ℝ × ℝ))
      (tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds)
      (Eventually.of_forall fun k => ?_)
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨(k : ℝ) + 1, hk.le, _, ⟨1 / ((k : ℝ) + 1), ⟨by positivity, ?_⟩, rfl⟩, ?_⟩
    · rw [div_le_one hk]; linarith [Nat.cast_nonneg (α := ℝ) k]
    · ext <;> simp <;> field_simp
  obtain ⟨c, -, x, ⟨t, -, rfl⟩, h⟩ := hmem
  have h1 : (0 : ℝ) = c * t ^ 2 := by simpa using congrArg Prod.fst h
  have h2 : (1 : ℝ) = c * t := by simpa using congrArg Prod.snd h
  have h3 : c * t ^ 2 = t := by rw [pow_two, ← mul_assoc, ← h2, one_mul]
  rw [← h1] at h3
  rw [← h3, mul_zero] at h2
  exact one_ne_zero h2

namespace Matrix

variable {ι m n : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- A positive semidefinite matrix of trace one has entries of absolute value at most one. -/
theorem norm_apply_le_one_of_trace_eq_one {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (htr : A.trace = 1) (i j : ι) : ‖A i j‖ ≤ 1 := by
  have hd : ∀ k, 0 ≤ (A k k).re ∧ (A k k).im = 0 := fun k => by
    have := Complex.nonneg_iff.mp (hA.diag_nonneg (i := k))
    exact ⟨this.1, this.2.symm⟩
  have hle : ∀ k, (A k k).re ≤ 1 := fun k => by
    have h1 : (A.trace).re = ∑ l, (A l l).re := by simp [trace]
    rw [htr, Complex.one_re] at h1
    rw [h1]
    exact Finset.single_le_sum (f := fun l => (A l l).re) (fun l _ => (hd l).1)
      (Finset.mem_univ k)
  have hdet := (hA.submatrix ![i, j]).det_nonneg
  rw [det_fin_two] at hdet
  simp only [submatrix_apply, cons_val_zero, cons_val_one] at hdet
  have hji : A j i = star (A i j) := (hA.1.apply j i).symm
  have h2 := (Complex.nonneg_iff.mp hdet).1
  rw [hji, Complex.sub_re, Complex.mul_re, (hd i).2, (hd j).2, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h2
  have h3 : ‖A i j‖ ^ 2 ≤ 1 := by nlinarith [hle i, hle j, (hd i).1, (hd j).1]
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h3

/-- The positive semidefinite matrices of trace one. -/
def traceOnePSD (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ) :=
  {A | A.PosSemidef ∧ A.trace = 1}

/-- The positive semidefinite matrices of trace one form a compact set. -/
theorem isCompact_traceOnePSD : IsCompact (traceOnePSD ι) := by
  have hc : IsCompact {A : Matrix ι ι ℂ | ∀ i j, A i j ∈ Metric.closedBall (0 : ℂ) 1} :=
    IsCompact.matrix (isCompact_closedBall 0 1)
  refine hc.of_isClosed_subset ?_ fun A hA i j => ?_
  · exact posSemidef_is_closed.inter (isClosed_eq (by fun_prop) continuous_const)
  · rw [mem_closedBall_zero_iff]
    exact norm_apply_le_one_of_trace_eq_one hA.1 hA.2 i j

/-- A positive semidefinite matrix of trace one exists when the index type is non-empty. -/
theorem traceOnePSD_nonempty [Nonempty ι] : (traceOnePSD ι).Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  refine ⟨vecMulVec (Pi.single a 1) (star (Pi.single a 1)), posSemidef_vecMulVec_self_star _, ?_⟩
  simp [trace, vecMulVec_apply, Pi.single_apply]

/-- A positive semidefinite matrix is its trace times a positive semidefinite matrix of trace
one. -/
theorem PosSemidef.exists_traceOne [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ∃ A' ∈ traceOnePSD ι, A = (A.trace).re • A' ∧ 0 ≤ (A.trace).re := by
  have htr := Complex.nonneg_iff.mp hA.trace_nonneg
  by_cases h0 : A.trace = 0
  · obtain ⟨E, hE⟩ := traceOnePSD_nonempty (ι := ι)
    exact ⟨E, hE, by simp [hA.trace_eq_zero_iff.mp h0], htr.1⟩
  · have hre : (A.trace).re ≠ 0 := fun h => h0 (Complex.ext (by simpa using h) htr.2.symm)
    have hpos : 0 < (A.trace).re := lt_of_le_of_ne htr.1 (Ne.symm hre)
    refine ⟨(A.trace).re⁻¹ • A, ⟨hA.smul (inv_nonneg.mpr htr.1), ?_⟩, ?_, htr.1⟩
    · rw [trace_smul]
      apply Complex.ext
      · simp [hre]
      · simp [← htr.2]
    · rw [smul_smul, mul_inv_cancel₀ hre, one_smul]

/-- Kronecker products of two positive semidefinite matrices of trace one. -/
def prodSet (m n : Type*) [Fintype m] [Fintype n] : Set (Matrix (m × n) (m × n) ℂ) :=
  (fun p : Matrix m m ℂ × Matrix n n ℂ => p.1 ⊗ₖ p.2) '' (traceOnePSD m ×ˢ traceOnePSD n)

theorem isCompact_prodSet : IsCompact (prodSet m n) := by
  refine (isCompact_traceOnePSD.prod isCompact_traceOnePSD).image ?_
  refine continuous_matrix fun x y => ?_
  exact (continuous_fst.matrix_elem x.1 y.1).mul (continuous_snd.matrix_elem x.2 y.2)

/-- Weights of a convex combination of `k` terms: nonnegative, with sum one. -/
def weightSet (k : ℕ) : Set (Fin k → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem isCompact_weightSet (k : ℕ) : IsCompact (weightSet k) := by
  refine (isCompact_univ_pi fun _ : Fin k => isCompact_Icc (a := (0 : ℝ))
    (b := 1)).of_isClosed_subset ?_ fun w hw i _ => ⟨hw.1 i, ?_⟩
  · have h1 : IsClosed {w : Fin k → ℝ | ∀ i, 0 ≤ w i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact h1.inter (isClosed_eq (by fun_prop) continuous_const)
  · rw [← hw.2]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

/-- Convex combinations of exactly `k` elements of `prodSet`. -/
def combSet (m n : Type*) [Fintype m] [Fintype n] (k : ℕ) : Set (Matrix (m × n) (m × n) ℂ) :=
  (fun p : (Fin k → ℝ) × (Fin k → Matrix (m × n) (m × n) ℂ) => ∑ i, p.1 i • p.2 i) ''
    (weightSet k ×ˢ Set.pi Set.univ fun _ => prodSet m n)

theorem isCompact_combSet (k : ℕ) : IsCompact (combSet m n k) := by
  refine ((isCompact_weightSet k).prod
    (isCompact_univ_pi fun _ => isCompact_prodSet)).image ?_
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

/-- Convex combinations of at most `d + 1` elements of `prodSet`, `d` the real dimension of the
matrix space. By Carathéodory's theorem this is the convex hull of `prodSet`; only the inclusion
of the hull in this set is used (in `IsSeparableMatrix.exists_cone`). -/
def hullSet (m n : Type*) [Fintype m] [Fintype n] : Set (Matrix (m × n) (m × n) ℂ) :=
  ⋃ k ∈ Finset.range (Module.finrank ℝ (Matrix (m × n) (m × n) ℂ) + 2), combSet m n k

theorem isCompact_hullSet : IsCompact (hullSet m n) :=
  Finset.isCompact_biUnion _ fun k _ => isCompact_combSet k

theorem trace_kronecker_of_mem_prodSet {z : Matrix (m × n) (m × n) ℂ} (hz : z ∈ prodSet m n) :
    z.trace = 1 := by
  obtain ⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩ := hz
  simp [trace_kronecker, hA.2, hB.2]

theorem isSeparableMatrix_of_mem_prodSet {z : Matrix (m × n) (m × n) ℂ}
    (hz : z ∈ prodSet m n) : ∃ (A : Matrix m m ℂ) (B : Matrix n n ℂ),
      A.PosSemidef ∧ B.PosSemidef ∧ z = A ⊗ₖ B := by
  obtain ⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩ := hz
  exact ⟨A, B, hA.1, hB.1, rfl⟩

/-- Every element of `hullSet` has trace one. -/
theorem trace_eq_one_of_mem_hullSet {x : Matrix (m × n) (m × n) ℂ} (hx : x ∈ hullSet m n) :
    x.trace = 1 := by
  simp only [hullSet, Set.mem_iUnion] at hx
  obtain ⟨k, -, ⟨w, z⟩, ⟨hw, hz⟩, rfl⟩ := hx
  have hz' : ∀ i, (z i).trace = 1 := fun i =>
    trace_kronecker_of_mem_prodSet (hz i (Set.mem_univ i))
  simp only [trace_sum, trace_smul, hz', Complex.real_smul, mul_one]
  rw [← Complex.ofReal_sum, hw.2, Complex.ofReal_one]

/-- A nonnegative multiple of an element of `hullSet` is separable. -/
theorem isSeparableMatrix_smul_of_mem_hullSet {c : ℝ} (hc : 0 ≤ c)
    {x : Matrix (m × n) (m × n) ℂ} (hx : x ∈ hullSet m n) : IsSeparableMatrix (c • x) := by
  simp only [hullSet, Set.mem_iUnion] at hx
  obtain ⟨k, -, ⟨w, z⟩, ⟨hw, hz⟩, rfl⟩ := hx
  choose A B hA hB hAB using fun i => isSeparableMatrix_of_mem_prodSet (hz i (Set.mem_univ i))
  refine ⟨k, fun i => c * w i, A, B, fun i => mul_nonneg hc (hw.1 i), hA, hB, ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← hAB i]

/-- **Every separable matrix is a nonnegative multiple of an element of `hullSet`.** The
product terms are normalised by their traces; Carathéodory's theorem bounds their number. -/
theorem IsSeparableMatrix.exists_cone [Nonempty m] [Nonempty n]
    {σ : Matrix (m × n) (m × n) ℂ} (h : IsSeparableMatrix σ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ x ∈ hullSet m n, σ = c • x := by
  obtain ⟨k, p, A, B, hp, hA, hB, rfl⟩ := h
  choose A' hA' hAeq hAtr using fun i => (hA i).exists_traceOne
  choose B' hB' hBeq hBtr using fun i => (hB i).exists_traceOne
  set τ : Fin k → ℝ := fun i => p i * ((A i).trace.re * (B i).trace.re) with hτ
  set Z : Fin k → Matrix (m × n) (m × n) ℂ := fun i => A' i ⊗ₖ B' i with hZ
  have hτ0 : ∀ i, 0 ≤ τ i := fun i => mul_nonneg (hp i) (mul_nonneg (hAtr i) (hBtr i))
  have hZmem : ∀ i, Z i ∈ prodSet m n := fun i => ⟨(A' i, B' i), ⟨hA' i, hB' i⟩, rfl⟩
  have hσ : ∑ i, p i • (A i ⊗ₖ B i) = ∑ i, τ i • Z i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hAeq i, hBeq i]
    rw [hτ, hZ]
    ext x y
    simp only [smul_apply, kroneckerMap_apply, Complex.real_smul]
    push_cast
    ring
  rw [hσ]
  rcases (Finset.sum_nonneg fun i _ => hτ0 i : 0 ≤ ∑ i, τ i).eq_or_lt with hT | hT
  · -- all weights vanish: the matrix is zero
    have hz : ∀ i, τ i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hτ0 i).mp hT.symm i (Finset.mem_univ i)
    obtain ⟨E, hE⟩ := traceOnePSD_nonempty (ι := m)
    obtain ⟨F, hF⟩ := traceOnePSD_nonempty (ι := n)
    refine ⟨0, le_rfl, E ⊗ₖ F, ?_, by simp [hz]⟩
    simp only [hullSet, Set.mem_iUnion]
    refine ⟨1, Finset.mem_range.mpr (by omega), (fun _ => 1, fun _ => E ⊗ₖ F), ⟨?_, ?_⟩, ?_⟩
    · exact ⟨fun _ => zero_le_one, by simp⟩
    · exact fun _ _ => ⟨(E, F), ⟨hE, hF⟩, rfl⟩
    · simp
  · have hy : Finset.univ.centerMass τ Z ∈ convexHull ℝ (prodSet m n) :=
      Finset.centerMass_mem_convexHull _ (fun i _ => hτ0 i) hT fun i _ => hZmem i
    obtain ⟨ι', _, z, w, hz, hai, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hy
    have hcard : Fintype.card ι' ≤ Module.finrank ℝ (Matrix (m × n) (m × n) ℂ) + 1 :=
      hai.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    refine ⟨∑ i, τ i, hT.le, Finset.univ.centerMass τ Z, ?_, ?_⟩
    · simp only [hullSet, Set.mem_iUnion]
      refine ⟨Fintype.card ι', Finset.mem_range.mpr (by omega),
        (fun j => w ((Fintype.equivFin ι').symm j), fun j => z ((Fintype.equivFin ι').symm j)),
        ⟨⟨fun j => (hw _).le, ?_⟩, fun j _ => hz (Set.mem_range_self _)⟩, ?_⟩
      · rw [← hw1]
        exact Equiv.sum_comp (Fintype.equivFin ι').symm w
      · rw [← hsum]
        exact Equiv.sum_comp (Fintype.equivFin ι').symm fun i => w i • z i
    · rw [Finset.centerMass, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]

/-- For non-empty `m`, `n`: separable means a nonnegative multiple of an element of the compact
set `hullSet`. -/
theorem isSeparableMatrix_iff_cone [Nonempty m] [Nonempty n]
    {σ : Matrix (m × n) (m × n) ℂ} :
    IsSeparableMatrix σ ↔ ∃ c : ℝ, 0 ≤ c ∧ ∃ x ∈ hullSet m n, σ = c • x :=
  ⟨fun h => h.exists_cone,
    fun ⟨_, hc, _, hx, h⟩ => h ▸ isSeparableMatrix_smul_of_mem_hullSet hc hx⟩

/-- **The set of separable matrices is closed** (entrywise topology). -/
theorem isClosed_setOf_isSeparableMatrix :
    IsClosed {σ : Matrix (m × n) (m × n) ℂ | IsSeparableMatrix σ} := by
  rcases isEmpty_or_nonempty (m × n) with he | hne
  · -- no branches: the matrix space is a single point
    have : Subsingleton (Matrix (m × n) (m × n) ℂ) := Matrix.subsingleton_of_empty_left
    exact isClosed_discrete _
  · have hm : Nonempty m := hne.map Prod.fst
    have hn : Nonempty n := hne.map Prod.snd
    have : FirstCountableTopology (Matrix (m × n) (m × n) ℂ) :=
      inferInstanceAs (FirstCountableTopology (m × n → m × n → ℂ))
    have key := isClosed_cone_of_isCompact (isCompact_hullSet (m := m) (n := n))
      (fun σ => (σ.trace).re) (by fun_prop)
      (fun c x => by simp [trace_smul]) (fun x hx => by simp [trace_eq_one_of_mem_hullSet hx])
    convert key using 1
    ext σ
    exact isSeparableMatrix_iff_cone

/-- **A limit of separable matrices is separable.** -/
theorem isSeparableLimit_iff {ρ : Matrix (m × n) (m × n) ℂ} :
    IsSeparableLimit ρ ↔ IsSeparableMatrix ρ := by
  rw [IsSeparableLimit, isClosed_setOf_isSeparableMatrix.closure_eq]
  rfl

theorem IsSeparableLimit.isSeparableMatrix {ρ : Matrix (m × n) (m × n) ℂ}
    (h : IsSeparableLimit ρ) : IsSeparableMatrix ρ :=
  isSeparableLimit_iff.mp h

end Matrix

namespace SeparableBelow

variable {m n κ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype κ]

/-- **One pair below threshold: separable matrices evolve into separable matrices.** For
`C ≥ 0`, `s² (1 + C²) ≤ C²`, `t ≥ 0`. -/
theorem pair_evolve_isSeparable {C s : ℝ} (u : m → ℝ) (v : n → ℝ) (hC : 0 ≤ C)
    (hs : s ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : IsSeparableMatrix ρ) :
    IsSeparableMatrix (evolve ρ (SinglePair.gen C C (C * s) s u v) t) :=
  (pair_evolve_isSeparableLimit_of_separable u v hC hs ht hρ).isSeparableMatrix

/-- **General branch sets below threshold: separable matrices evolve into separable
matrices.** If every mode satisfies `s i ² (1 + C²) ≤ C²`, then for every `t ≥ 0`. -/
theorem general_evolve_isSeparable {C : ℝ} {s : κ → ℝ} (x : κ → m → ℝ) (y : κ → n → ℝ)
    (φA : m → ℝ) (φB : n → ℝ) (hC : 0 ≤ C) (hs : ∀ i, s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2) {t : ℝ}
    (ht : 0 ≤ t) {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsSeparableMatrix ρ) :
    IsSeparableMatrix (evolve ρ (GeneralBranch.gen C s x y φA φB) t) :=
  (general_evolve_isSeparableLimit_of_separable x y φA φB hC hs ht hρ).isSeparableMatrix

/-- **Both directions, for separability.** Suppose every mode has dual vectors and `C > 0`. A
product state with real non-zero amplitudes is separable at all times `t ≥ 0` exactly when
every mode is at or below threshold. -/
theorem isSeparableMatrix_forall_iff [DecidableEq κ] {C : ℝ} {s : κ → ℝ} {x : κ → m → ℝ}
    {y : κ → n → ℝ} (φA : m → ℝ) (φB : n → ℝ) (hC : 0 < C)
    (hdual : ∀ i₀, ∃ (q : m → ℝ) (r : n → ℝ), ∑ a, q a = 0 ∧ ∑ b, r b = 0 ∧
      (∀ i, ∑ a, q a * x i a = if i = i₀ then 1 else 0) ∧
      (∀ i, ∑ b, r b * y i b = if i = i₀ then 1 else 0))
    {ψ : m → ℝ} {φ : n → ℝ} (hψ : ∀ a, ψ a ≠ 0) (hφ : ∀ b, φ b ≠ 0) :
    (∀ t : ℝ, 0 ≤ t → IsSeparableMatrix
        (evolve (GeneralBranch.prodState ψ φ) (GeneralBranch.gen C s x y φA φB) t)) ↔
      ∀ i, s i ^ 2 * (1 + C ^ 2) ≤ C ^ 2 := by
  rw [← isSeparableLimit_forall_iff φA φB hC hdual hψ hφ]
  exact forall₂_congr fun t _ => isSeparableLimit_iff.symm

end SeparableBelow

#print axioms isClosed_cone_of_isCompact
#print axioms not_isClosed_cone_control
#print axioms Matrix.isCompact_hullSet
#print axioms Matrix.isSeparableMatrix_iff_cone
#print axioms Matrix.isClosed_setOf_isSeparableMatrix
#print axioms Matrix.isSeparableLimit_iff
#print axioms SeparableBelow.pair_evolve_isSeparable
#print axioms SeparableBelow.general_evolve_isSeparable
#print axioms SeparableBelow.isSeparableMatrix_forall_iff
