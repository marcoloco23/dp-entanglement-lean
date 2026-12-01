import QgcLean.ComplexAmplitudes
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Canonical coordinates exist, and the criterion for the paper's generator

Setting. `E` is a finite-dimensional real inner product space (in the paper: mass densities
with the smeared Coulomb form; here abstract). Body `A` has branches `a : m` with vectors
`gA a : E`, body `B` has branches `b : n` with vectors `gB b : E` (masses absorbed). The
paper's generator, Eq. (Lambda) of `sections/criterion.tex` with `F(a,b) = ⟪gA a, gB b⟫`, is

  `Λ(ab, a'b') = i (⟪gA a, gB b⟫ − ⟪gA a', gB b'⟫) − (C/2) ‖(gA a − gA a') + (gB b − gB b')‖²`

(`paperGen`). `diffSpace g a₀` is the span of the differences `g a − g a₀`; it contains every
difference `g a − g a'` (`sub_mem_diffSpace`), so it does not depend on the reference branch.

Proved here, in plain words:

* principal vectors for two subspaces `VA`, `VB` of `E` (`exists_principal`): from an
  orthonormal eigenbasis `e i` of the symmetric operator `P_A P_B P_A` (the spectral theorem),
  with `s i = ‖P_B P_A e i‖` and `e' i = P_B P_A e i / s i`, one gets `0 ≤ s i ≤ 1`, `e i ∈ VA`
  whenever `s i ≠ 0`, `e' i ∈ VB`, `⟪e' i, e' j⟫ = [i = j and s i ≠ 0]`, and
  `⟪u, v⟫ = ∑ i, s i ⟪e i, u⟫ ⟪e' i, v⟫` for `u ∈ VA`, `v ∈ VB`;
* the same completed to a full set of modes (`exists_modes`): the part of `VB` not reached by
  the `e' i` is carried by extra modes with `s = 0`;
* **canonical coordinates exist** (`exists_canonical_coordinates`): there are a finite set of
  modes, numbers `0 ≤ s k ≤ 1`, real coordinates `x k a`, `y k b` and local phases with
  `paperGen C gA gB = GeneralBranch.gen C s x y φA φB`, entry by entry, with a diagonal `s`
  (the full singular value decomposition, not the weaker cross-matrix version); every mode with
  `s k ≠ 0` has the dual vectors `q`, `r` that `GeneralBranchEntangle` assumes; every such
  `s k` is `⟪u, v⟫` for unit vectors `u ∈ diffSpace gA a₀`, `v ∈ diffSpace gB b₀`; and if
  `s k ² ≤ θ` for all `k` then `⟪u, v⟫² ≤ θ ‖u‖² ‖v‖²` on these spaces. The last two say that
  the largest `s k` is the paper's `ρ_max`;
* **the criterion for the paper's generator** (`prodState_isSeparable_forall_iff`,
  `isSeparable_forall_iff`): for `C > 0`, a product state with non-zero amplitudes (complex
  allowed), and equally the whole set of separable initial matrices, stays separable at all
  `t ≥ 0` if and only if `⟪u, v⟫² (1 + C²) ≤ C² ‖u‖² ‖v‖²` for all `u ∈ diffSpace gA a₀`,
  `v ∈ diffSpace gB b₀`, that is, `ρ_max ≤ C / √(1 + C²)`.

Assumed: only what is in the statements. No spanning or non-degeneracy hypothesis on the
branches is needed: the dual vectors come from `e i ∈ VA`, `e' i ∈ VB` and the definition of
`diffSpace` as a span.

Not proved here: `ρ_max` is not introduced as a number (a supremum or an operator norm); the
threshold is stated as the inequality above for all `u`, `v`. The Coulomb form, the Gaussian
smearing and the paper's kernels do not appear: `E` and its inner product are abstract.
-/

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ComplexOrder
open Matrix

namespace Canonical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Principal vectors of two subspaces.** -/
theorem exists_principal (VA VB : Submodule ℝ E) :
    ∃ (e e' : Fin (Module.finrank ℝ E) → E) (s : Fin (Module.finrank ℝ E) → ℝ),
      (∀ w w' : E, ∑ i, ⟪e i, w⟫ * ⟪e i, w'⟫ = ⟪w, w'⟫) ∧
      (∀ i j, ⟪e i, e j⟫ = if i = j then 1 else 0) ∧
      (∀ i, s i ≠ 0 → e i ∈ VA) ∧
      (∀ i, e' i ∈ VB) ∧
      (∀ i j, ⟪e' i, e' j⟫ = if i = j ∧ s i ≠ 0 then 1 else 0) ∧
      (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧
      (∀ u ∈ VA, ∀ v ∈ VB, ⟪u, v⟫ = ∑ i, s i * ⟪e i, u⟫ * ⟪e' i, v⟫) := by
  -- the spectral theorem for `P_A P_B P_A`
  obtain ⟨b, lam, hTb0⟩ : ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (lam : Fin (Module.finrank ℝ E) → ℝ), ∀ i,
        VA.starProjection (VB.starProjection (VA.starProjection (b i))) = lam i • b i := by
    have hT : ((VA.starProjection : E →ₗ[ℝ] E) ∘ₗ (VB.starProjection : E →ₗ[ℝ] E) ∘ₗ
        (VA.starProjection : E →ₗ[ℝ] E)).IsSymmetric := fun x y => by
      simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply]
      rw [VA.inner_starProjection_left_eq_right, VB.inner_starProjection_left_eq_right,
        VA.inner_starProjection_left_eq_right]
    refine ⟨hT.eigenvectorBasis rfl, hT.eigenvalues rfl, fun i => ?_⟩
    have h := hT.apply_eigenvectorBasis rfl i
    simpa only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      RCLike.ofReal_real_eq_id, id] using h
  obtain ⟨PA, hPA⟩ : ∃ PA : E → E, ∀ w, VA.starProjection w = PA w := ⟨_, fun _ => rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ PB : E → E, ∀ w, VB.starProjection w = PB w := ⟨_, fun _ => rfl⟩
  have symA : ∀ x y : E, ⟪PA x, y⟫ = ⟪x, PA y⟫ := fun x y => by
    rw [← hPA, ← hPA]; exact VA.inner_starProjection_left_eq_right x y
  have symB : ∀ x y : E, ⟪PB x, y⟫ = ⟪x, PB y⟫ := fun x y => by
    rw [← hPB, ← hPB]; exact VB.inner_starProjection_left_eq_right x y
  have fixA : ∀ u ∈ VA, PA u = u := fun u hu => by
    rw [← hPA]; exact Submodule.starProjection_eq_self_iff.mpr hu
  have fixB : ∀ v ∈ VB, PB v = v := fun v hv => by
    rw [← hPB]; exact Submodule.starProjection_eq_self_iff.mpr hv
  have memA : ∀ w, PA w ∈ VA := fun w => by rw [← hPA]; exact VA.starProjection_apply_mem w
  have memB : ∀ w, PB w ∈ VB := fun w => by rw [← hPB]; exact VB.starProjection_apply_mem w
  have nrmA : ∀ w, ‖PA w‖ ≤ ‖w‖ := fun w => by
    rw [← hPA]; exact VA.norm_starProjection_apply_le w
  have nrmB : ∀ w, ‖PB w‖ ≤ ‖w‖ := fun w => by
    rw [← hPB]; exact VB.norm_starProjection_apply_le w
  have hTb : ∀ i, PA (PB (PA (b i))) = lam i • b i := fun i => by
    rw [← hPA, ← hPB, ← hPA]; exact hTb0 i
  have hb : ∀ i j, ⟪b i, b j⟫ = if i = j then 1 else 0 := orthonormal_iff_ite.mp b.orthonormal
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank ℝ E) → E, ∀ i, g i = PB (PA (b i)) :=
    ⟨_, fun _ => rfl⟩
  have hgg : ∀ i j, ⟪g i, g j⟫ = if i = j then lam i else 0 := fun i j => by
    rw [hg, hg, symB, fixB _ (memB _), symA, hTb, inner_smul_right, hb]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  obtain ⟨s, hs⟩ : ∃ s : Fin (Module.finrank ℝ E) → ℝ, ∀ i, s i = ‖g i‖ := ⟨_, fun _ => rfl⟩
  have hs2 : ∀ i, s i ^ 2 = lam i := fun i => by
    rw [hs, ← real_inner_self_eq_norm_sq, hgg]
    simp
  obtain ⟨e', he'⟩ : ∃ e' : Fin (Module.finrank ℝ E) → E, ∀ i, e' i = (s i)⁻¹ • g i :=
    ⟨_, fun _ => rfl⟩
  have hge : ∀ i, g i = s i • e' i := fun i => by
    by_cases h : s i = 0
    · have h0 : g i = 0 := norm_eq_zero.mp ((hs i).symm.trans h)
      rw [he', h0, smul_zero, smul_zero]
    · rw [he', smul_smul, mul_inv_cancel₀ h, one_smul]
  refine ⟨fun i => b i, e', s, ?_, hb, ?_, ?_, ?_, ?_, ?_⟩
  · intro w w'
    rw [← b.sum_inner_mul_inner w w']
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  · intro i hi
    have hl : lam i ≠ 0 := by rw [← hs2]; exact pow_ne_zero 2 hi
    have h : b i = (lam i)⁻¹ • PA (PB (PA (b i))) := by
      rw [hTb, smul_smul, inv_mul_cancel₀ hl, one_smul]
    show b i ∈ VA
    rw [h]
    exact VA.smul_mem _ (memA _)
  · intro i
    rw [he', hg]
    exact VB.smul_mem _ (memB _)
  · intro i j
    rw [he', he', real_inner_smul_left, real_inner_smul_right, hgg]
    by_cases hij : i = j
    · subst hij
      by_cases h : s i = 0
      · simp [h]
      · have e1 : (s i)⁻¹ * ((s i)⁻¹ * s i ^ 2) = 1 := by field_simp
        simp [h, ← hs2, e1]
    · simp [hij]
  · intro i
    refine ⟨by rw [hs]; exact norm_nonneg _, ?_⟩
    rw [hs, hg]
    calc ‖PB (PA (b i))‖ ≤ ‖PA (b i)‖ := nrmB _
      _ ≤ ‖b i‖ := nrmA _
      _ = 1 := b.orthonormal.1 i
  · intro u hu v hv
    have h0 : ⟪u, v⟫ = ⟪u, PA v⟫ := by rw [← symA, fixA u hu]
    rw [h0, ← b.sum_inner_mul_inner u (PA v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ⟪b i, PA v⟫ = s i * ⟪e' i, v⟫ := by
      rw [← symA, ← fixB v hv, ← symB, fixB v hv, ← hg, hge, real_inner_smul_left]
    rw [h1, real_inner_comm]
    ring

/-- **Modes for two subspaces.** The principal vectors of `exists_principal`, completed by
modes with `s = 0` that carry the rest of `VB`. -/
theorem exists_modes (VA VB : Submodule ℝ E) :
    ∃ (d : ℕ) (s : Fin d ⊕ Fin d → ℝ) (α β : Fin d ⊕ Fin d → E),
      (∀ k, 0 ≤ s k ∧ s k ≤ 1) ∧
      (∀ u : E, ∑ k, ⟪α k, u⟫ ^ 2 = ‖u‖ ^ 2) ∧
      (∀ v : E, ∑ k, ⟪β k, v⟫ ^ 2 = ‖v‖ ^ 2) ∧
      (∀ u ∈ VA, ∀ v ∈ VB, ∑ k, s k * (⟪α k, u⟫ * ⟪β k, v⟫) = ⟪u, v⟫) ∧
      (∀ k₀, s k₀ ≠ 0 → α k₀ ∈ VA ∧ β k₀ ∈ VB ∧
        (∀ k, ⟪α k, α k₀⟫ = if k = k₀ then 1 else 0) ∧
        (∀ k, ⟪β k, β k₀⟫ = if k = k₀ then 1 else 0)) := by
  obtain ⟨e, e', s, hpar, hee, heA, he'B, he', hs, h3⟩ := exists_principal VA VB
  obtain ⟨Q, hQ⟩ : ∃ Q : E → E, ∀ w, Q w = w - ∑ i, ⟪e' i, w⟫ • e' i := ⟨_, fun _ => rfl⟩
  have he'0 : ∀ i, s i = 0 → e' i = 0 := fun i hi => by
    have h := he' i i
    simp only [hi, ne_eq, not_true_eq_false, and_false, ite_false] at h
    exact inner_self_eq_zero.mp h
  have hQr : ∀ w z, ⟪Q w, z⟫ = ⟪w, z⟫ - ∑ i, ⟪e' i, w⟫ * ⟪e' i, z⟫ := fun w z => by
    rw [hQ, inner_sub_left, sum_inner]
    simp only [real_inner_smul_left]
  have hQe : ∀ w j, ⟪Q w, e' j⟫ = 0 := fun w j => by
    rw [hQr]
    simp only [he']
    by_cases hj : s j = 0
    · have h : ∀ i, (if i = j ∧ s i ≠ 0 then (1 : ℝ) else 0) = 0 := fun i => by
        by_cases h : i = j
        · subst h; simp [hj]
        · simp [h]
      simp [h, he'0 j hj]
    · have h : ∀ i, (if i = j ∧ s i ≠ 0 then (1 : ℝ) else 0) = if i = j then 1 else 0 :=
        fun i => by
          by_cases h : i = j
          · subst h; simp [hj]
          · simp [h]
      simp [h, real_inner_comm]
  have hQQ : ∀ w, ⟪Q w, Q w⟫ = ⟪w, w⟫ - ∑ i, ⟪e' i, w⟫ ^ 2 := fun w => by
    calc ⟪Q w, Q w⟫ = ⟪Q w, w - ∑ i, ⟪e' i, w⟫ • e' i⟫ := by rw [← hQ w]
      _ = ⟪Q w, w⟫ := by
        rw [inner_sub_right, inner_sum]
        simp [real_inner_smul_right, hQe]
      _ = _ := by rw [hQr]; simp [pow_two]
  have hQs : ∀ w z, ⟪Q w, z⟫ = ⟪Q z, w⟫ := fun w z => by
    rw [hQr, hQr, real_inner_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨_, Sum.elim s fun _ => 0, Sum.elim e fun _ => 0, Sum.elim e' fun l => Q (e l),
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | l)
    · exact hs i
    · simp
  · intro u
    rw [Fintype.sum_sum_type, ← real_inner_self_eq_norm_sq, ← hpar u u]
    simp [pow_two]
  · intro v
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h : ∑ l, ⟪Q (e l), v⟫ ^ 2 = ⟪Q v, Q v⟫ := by
      rw [← hpar]
      exact Finset.sum_congr rfl fun l _ => by rw [hQs, real_inner_comm, pow_two]
    rw [h, hQQ, real_inner_self_eq_norm_sq]
    ring
  · intro u hu v hv
    rw [Fintype.sum_sum_type, h3 u hu v hv]
    simp [mul_assoc]
  · rintro (i₀ | l) h0
    · simp only [Sum.elim_inl] at h0
      refine ⟨heA i₀ h0, he'B i₀, ?_, ?_⟩
      · rintro (i | l)
        · simp [hee]
        · simp
      · rintro (i | l)
        · by_cases h : i = i₀
          · subst h
            simp only [Sum.elim_inl, he']
            simp [h0]
          · simp only [Sum.elim_inl, he']
            simp [h]
        · simp [hQe]
    · simp at h0

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The paper's generator, for branch vectors `gA a`, `gB b` in a real inner product space. -/
noncomputable def paperGen (C : ℝ) (gA : m → E) (gB : n → E) : Matrix (m × n) (m × n) ℂ :=
  of fun p q => Complex.I * ((⟪gA p.1, gB p.2⟫ - ⟪gA q.1, gB q.2⟫ : ℝ) : ℂ) -
    ((C / 2 * ‖(gA p.1 - gA q.1) + (gB p.2 - gB q.2)‖ ^ 2 : ℝ) : ℂ)

/-- The span of the differences `g a − g a₀`. -/
def diffSpace (g : m → E) (a₀ : m) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun a => g a - g a₀)

/-- Every difference of two branch vectors lies in `diffSpace`, whatever the reference. -/
theorem sub_mem_diffSpace (g : m → E) (a₀ a a' : m) : g a - g a' ∈ diffSpace g a₀ := by
  have h : g a - g a' = (g a - g a₀) - (g a' - g a₀) := by abel
  rw [h]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨a, rfl⟩) (Submodule.subset_span ⟨a', rfl⟩)

/-- A vector of `diffSpace` is a combination of the branch vectors with coefficients of zero
sum. -/
theorem exists_dual [DecidableEq m] (g : m → E) (a₀ : m) {z : E} (hz : z ∈ diffSpace g a₀) :
    ∃ q : m → ℝ, ∑ a, q a = 0 ∧ ∀ w : E, ∑ a, q a * ⟪w, g a - g a₀⟫ = ⟪w, z⟫ := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  refine ⟨fun a => c a - if a = a₀ then ∑ a', c a' else 0, by simp [Finset.sum_sub_distrib],
    fun w => ?_⟩
  rw [← hc, inner_sum]
  simp [sub_mul, Finset.sum_sub_distrib, real_inner_smul_right]

/-- **Canonical coordinates exist.** See the file header for the plain-word statement. -/
theorem exists_canonical_coordinates [DecidableEq m] [DecidableEq n] (C : ℝ) (gA : m → E)
    (gB : n → E) (a₀ : m) (b₀ : n) :
    ∃ (d : ℕ) (s : Fin d ⊕ Fin d → ℝ) (x : Fin d ⊕ Fin d → m → ℝ) (y : Fin d ⊕ Fin d → n → ℝ)
      (φA : m → ℝ) (φB : n → ℝ),
      (∀ k, 0 ≤ s k ∧ s k ≤ 1) ∧
      paperGen C gA gB = GeneralBranch.gen C s x y φA φB ∧
      (∀ k₀, s k₀ ≠ 0 → ∃ (q : m → ℝ) (r : n → ℝ), ∑ a, q a = 0 ∧ ∑ b, r b = 0 ∧
        (∀ k, ∑ a, q a * x k a = if k = k₀ then 1 else 0) ∧
        (∀ k, ∑ b, r b * y k b = if k = k₀ then 1 else 0)) ∧
      (∀ k, s k ≠ 0 → ∃ u ∈ diffSpace gA a₀, ∃ v ∈ diffSpace gB b₀,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = s k) ∧
      (∀ θ : ℝ, (∀ k, s k ^ 2 ≤ θ) → ∀ u ∈ diffSpace gA a₀, ∀ v ∈ diffSpace gB b₀,
        ⟪u, v⟫ ^ 2 ≤ θ * (‖u‖ ^ 2 * ‖v‖ ^ 2)) := by
  obtain ⟨d, s, α, β, hs, hP1, hP2, hP3, hD⟩ :=
    exists_modes (diffSpace gA a₀) (diffSpace gB b₀)
  refine ⟨d, s, fun k a => ⟪α k, gA a - gA a₀⟫, fun k b => ⟪β k, gB b - gB b₀⟫,
    fun a => ⟪gA a - gA a₀, gB b₀⟫, fun b => ⟪gA a₀, gB b - gB b₀⟫, hs, ?_, ?_, ?_, ?_⟩
  · ext ⟨a, b⟩ ⟨a', b'⟩
    rw [GeneralBranch.gen_apply]
    simp only [paperGen, of_apply]
    have hx : ∀ k, ⟪α k, gA a - gA a₀⟫ - ⟪α k, gA a' - gA a₀⟫ = ⟪α k, gA a - gA a'⟫ :=
      fun k => by rw [← inner_sub_right]; congr 1; abel
    have hy : ∀ k, ⟪β k, gB b - gB b₀⟫ - ⟪β k, gB b' - gB b₀⟫ = ⟪β k, gB b - gB b'⟫ :=
      fun k => by rw [← inner_sub_right]; congr 1; abel
    have hmA := sub_mem_diffSpace gA a₀
    have hmB := sub_mem_diffSpace gB b₀
    have R1 : ∑ k, s k * (⟪α k, gA a - gA a₀⟫ * ⟪β k, gB b - gB b₀⟫ -
        ⟪α k, gA a' - gA a₀⟫ * ⟪β k, gB b' - gB b₀⟫) =
        ⟪gA a - gA a₀, gB b - gB b₀⟫ - ⟪gA a' - gA a₀, gB b' - gB b₀⟫ := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hP3 _ (hmA a a₀) _ (hmB b b₀), hP3 _ (hmA a' a₀) _ (hmB b' b₀)]
    have R2 : ∑ k, (C / 2 * (⟪α k, gA a - gA a₀⟫ - ⟪α k, gA a' - gA a₀⟫) ^ 2 +
        C / 2 * (⟪β k, gB b - gB b₀⟫ - ⟪β k, gB b' - gB b₀⟫) ^ 2 +
        C * s k * (⟪α k, gA a - gA a₀⟫ - ⟪α k, gA a' - gA a₀⟫) *
          (⟪β k, gB b - gB b₀⟫ - ⟪β k, gB b' - gB b₀⟫)) =
        C / 2 * ‖(gA a - gA a') + (gB b - gB b')‖ ^ 2 := by
      simp only [hx, hy]
      calc _ = ∑ k, (C / 2 * ⟪α k, gA a - gA a'⟫ ^ 2 +
            C * (s k * (⟪α k, gA a - gA a'⟫ * ⟪β k, gB b - gB b'⟫)) +
            C / 2 * ⟪β k, gB b - gB b'⟫ ^ 2) := Finset.sum_congr rfl fun k _ => by ring
        _ = C / 2 * ∑ k, ⟪α k, gA a - gA a'⟫ ^ 2 +
            C * ∑ k, s k * (⟪α k, gA a - gA a'⟫ * ⟪β k, gB b - gB b'⟫) +
            C / 2 * ∑ k, ⟪β k, gB b - gB b'⟫ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum]
        _ = _ := by
          rw [hP1, hP2, hP3 _ (hmA a a') _ (hmB b b'), norm_add_sq_real]
          ring
    have R3 : ⟪gA a, gB b⟫ - ⟪gA a', gB b'⟫ =
        (⟪gA a - gA a₀, gB b - gB b₀⟫ - ⟪gA a' - gA a₀, gB b' - gB b₀⟫) +
        (⟪gA a - gA a₀, gB b₀⟫ - ⟪gA a' - gA a₀, gB b₀⟫) +
        (⟪gA a₀, gB b - gB b₀⟫ - ⟪gA a₀, gB b' - gB b₀⟫) := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
      R1, R2, R3]
    push_cast
    ring
  · intro k₀ h0
    obtain ⟨hαA, hβB, hα, hβ⟩ := hD k₀ h0
    obtain ⟨q, hq0, hq⟩ := exists_dual gA a₀ hαA
    obtain ⟨r, hr0, hr⟩ := exists_dual gB b₀ hβB
    exact ⟨q, r, hq0, hr0, fun k => (hq (α k)).trans (hα k), fun k => (hr (β k)).trans (hβ k)⟩
  · intro k₀ h0
    obtain ⟨hαA, hβB, hα, hβ⟩ := hD k₀ h0
    have n1 : ∀ z : E, ⟪z, z⟫ = 1 → ‖z‖ = 1 := fun z hz => by
      rw [real_inner_self_eq_norm_sq] at hz
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).mp hz
    refine ⟨α k₀, hαA, β k₀, hβB, n1 _ (by rw [hα]; simp), n1 _ (by rw [hβ]; simp), ?_⟩
    rw [← hP3 _ hαA _ hβB, Finset.sum_eq_single k₀]
    · rw [hα, hβ]
      simp
    · intro k _ hk
      rw [hα]
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ k₀) h
  · intro θ hθ u hu v hv
    rw [← hP3 u hu v hv, ← hP1 u, ← hP2 v]
    calc (∑ k, s k * (⟪α k, u⟫ * ⟪β k, v⟫)) ^ 2
        = (∑ k, (s k * ⟪α k, u⟫) * ⟪β k, v⟫) ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (∑ k, (s k * ⟪α k, u⟫) ^ 2) * ∑ k, ⟪β k, v⟫ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (θ * ∑ k, ⟪α k, u⟫ ^ 2) * ∑ k, ⟪β k, v⟫ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun k _ => sq_nonneg _)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (hθ k) (sq_nonneg _)
      _ = _ := by ring

/-- The threshold on every mode is the threshold on the two subspaces. -/
theorem threshold_iff {κ : Type*} [Fintype κ] {C : ℝ} {s : κ → ℝ} {VA VB : Submodule ℝ E}
    (hunit : ∀ k, s k ≠ 0 → ∃ u ∈ VA, ∃ v ∈ VB, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = s k)
    (hcs : ∀ θ : ℝ, (∀ k, s k ^ 2 ≤ θ) → ∀ u ∈ VA, ∀ v ∈ VB,
      ⟪u, v⟫ ^ 2 ≤ θ * (‖u‖ ^ 2 * ‖v‖ ^ 2)) :
    (∀ k, s k ^ 2 * (1 + C ^ 2) ≤ C ^ 2) ↔
      ∀ u ∈ VA, ∀ v ∈ VB, ⟪u, v⟫ ^ 2 * (1 + C ^ 2) ≤ C ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
  have hpos : (0 : ℝ) < 1 + C ^ 2 := by positivity
  constructor
  · intro h u hu v hv
    have hθ : ∀ k, s k ^ 2 ≤ C ^ 2 / (1 + C ^ 2) := fun k => by
      rw [le_div_iff₀ hpos]
      exact h k
    calc ⟪u, v⟫ ^ 2 * (1 + C ^ 2)
        ≤ C ^ 2 / (1 + C ^ 2) * (‖u‖ ^ 2 * ‖v‖ ^ 2) * (1 + C ^ 2) :=
          mul_le_mul_of_nonneg_right (hcs _ hθ u hu v hv) hpos.le
      _ = C ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by field_simp
  · intro h k
    by_cases h0 : s k = 0
    · rw [h0]
      nlinarith [sq_nonneg C]
    · obtain ⟨u, hu, v, hv, nu, nv, huv⟩ := hunit k h0
      have h1 := h u hu v hv
      rw [huv, nu, nv] at h1
      linarith

/-- **The criterion for the paper's generator, product states.** For `C > 0` and a product
state with complex non-zero amplitudes: the evolved matrix is separable at all `t ≥ 0` if and
only if `⟪u, v⟫² (1 + C²) ≤ C² ‖u‖² ‖v‖²` for all `u`, `v` in the two difference spaces, that
is, `ρ_max ≤ C / √(1 + C²)`. -/
theorem prodState_isSeparable_forall_iff [DecidableEq m] [DecidableEq n] {C : ℝ} (hC : 0 < C)
    (gA : m → E) (gB : n → E) (a₀ : m) (b₀ : n) {ψ : m → ℂ} {φ : n → ℂ} (hψ : ∀ a, ψ a ≠ 0)
    (hφ : ∀ b, φ b ≠ 0) :
    (∀ t : ℝ, 0 ≤ t → IsSeparableMatrix
        (evolve (GeneralBranch.prodStateC ψ φ) (paperGen C gA gB) t)) ↔
      ∀ u ∈ diffSpace gA a₀, ∀ v ∈ diffSpace gB b₀,
        ⟪u, v⟫ ^ 2 * (1 + C ^ 2) ≤ C ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
  obtain ⟨d, s, x, y, φA, φB, -, hgen, hdual, hunit, hcs⟩ :=
    exists_canonical_coordinates C gA gB a₀ b₀
  rw [hgen, GeneralBranch.isSeparableMatrix_forall_iff_complex φA φB hC hdual hψ hφ]
  exact threshold_iff hunit hcs

/-- **The criterion for the paper's generator, all separable initial matrices.** For `C > 0`:
every separable matrix stays separable at all `t ≥ 0` if and only if
`⟪u, v⟫² (1 + C²) ≤ C² ‖u‖² ‖v‖²` for all `u`, `v` in the two difference spaces. -/
theorem isSeparable_forall_iff [DecidableEq m] [DecidableEq n] {C : ℝ} (hC : 0 < C)
    (gA : m → E) (gB : n → E) (a₀ : m) (b₀ : n) :
    (∀ ρ : Matrix (m × n) (m × n) ℂ, IsSeparableMatrix ρ → ∀ t : ℝ, 0 ≤ t →
        IsSeparableMatrix (evolve ρ (paperGen C gA gB) t)) ↔
      ∀ u ∈ diffSpace gA a₀, ∀ v ∈ diffSpace gB b₀,
        ⟪u, v⟫ ^ 2 * (1 + C ^ 2) ≤ C ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
  constructor
  · intro h
    exact (prodState_isSeparable_forall_iff hC gA gB a₀ b₀ (ψ := fun _ => 1) (φ := fun _ => 1)
      (fun _ => one_ne_zero) (fun _ => one_ne_zero)).mp fun t ht =>
        h _ (GeneralBranch.prodStateC_isSeparable _ _) t ht
  · intro h ρ hρ t ht
    obtain ⟨d, s, x, y, φA, φB, -, hgen, -, hunit, hcs⟩ :=
      exists_canonical_coordinates C gA gB a₀ b₀
    rw [hgen]
    exact SeparableBelow.general_evolve_isSeparable x y φA φB hC.le
      ((threshold_iff hunit hcs).mpr h) ht hρ

/-- Control: two branches per body with `gA = (±1/2) e`, `gB = (±1/2) e` for one unit vector
`e` (both difference spaces are the line through `e`, so `ρ_max = 1`): for every `C > 0` some
separable matrix does not stay separable. -/
theorem control_parallel {C : ℝ} (hC : 0 < C) {e : E} (he : ‖e‖ = 1) :
    ¬ ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsSeparableMatrix ρ → ∀ t : ℝ, 0 ≤ t →
      IsSeparableMatrix (evolve ρ
        (paperGen C (fun a : Fin 2 => (if a = 0 then (1 / 2 : ℝ) else -1 / 2) • e)
          (fun b : Fin 2 => (if b = 0 then (1 / 2 : ℝ) else -1 / 2) • e)) t) := by
  intro h
  have h1 := (isSeparable_forall_iff hC _ _ 1 1).mp h e ?_ e ?_
  · rw [real_inner_self_eq_norm_sq, he] at h1
    nlinarith
  all_goals
    have := sub_mem_diffSpace (fun a : Fin 2 => (if a = 0 then (1 / 2 : ℝ) else -1 / 2) • e)
      1 0 1
    convert this using 1
    simp [← sub_smul]
    norm_num

end Canonical

#print axioms Canonical.exists_principal
#print axioms Canonical.exists_modes
#print axioms Canonical.exists_canonical_coordinates
#print axioms Canonical.prodState_isSeparable_forall_iff
#print axioms Canonical.isSeparable_forall_iff
#print axioms Canonical.control_parallel
