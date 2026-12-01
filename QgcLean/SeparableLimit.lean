-- Imported for its content (`hadamardPow`, `evolve`, `IsSeparableMatrix`) and so that lake
-- builds this file after the heavy chain, never beside it.
import QgcLean.GeneralBranchEntangle
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Entrywise products of separable matrices, and limits of separable matrices

Proved here, in plain words (`m`, `n` finite, matrices over `ℂ` indexed by `m × n`):

* a sum `∑ i, p i • (A i ⊗ₖ B i)` over any finite index type, with `p i ≥ 0` and `A i`, `B i`
  positive semidefinite, is separable (`IsSeparableMatrix.of_sum`);
* the entrywise (Hadamard) product of two separable matrices is separable
  (`IsSeparableMatrix.hadamard`), because
  `(A ⊗ₖ B) ⊙ (A' ⊗ₖ B') = (A ⊙ A') ⊗ₖ (B ⊙ B')` and the Schur product theorem keeps the factors
  positive semidefinite; hence entrywise powers of a separable matrix are separable
  (`IsSeparableMatrix.hadamardPow`);
* a product of local rank-one factors `f a · conj (f a') · g b · conj (g b')` is separable
  (`IsSeparableMatrix.rankOne`), and so is the all-ones matrix (`IsSeparableMatrix.ones`).

Definition. `IsSeparableLimit ρ` says that `ρ` lies in the topological closure of the set of
separable matrices. The topology on matrices is the product topology, so convergence is
convergence of every entry. Equivalently (`isSeparableLimit_iff_seq`): `ρ` is the entrywise
limit of a sequence of separable matrices.

Proved about it:

* a separable matrix is a limit of separable matrices (`IsSeparableMatrix.isSeparableLimit`);
* an entrywise limit of a sequence of separable matrices is one (`IsSeparableLimit.of_tendsto`);
* a limit of separable matrices is positive semidefinite (`IsSeparableLimit.posSemidef`), its
  partial transpose is again a limit of separable matrices (`IsSeparableLimit.partialTranspose`)
  and so is positive semidefinite (`IsSeparableLimit.partialTranspose_posSemidef`);
* the entrywise product of two limits of separable matrices is one
  (`IsSeparableLimit.hadamard`), in particular the product with a separable matrix; so is a
  finite entrywise product (`IsSeparableLimit.prod`).

Not proved in this file: that the set of separable matrices is closed. It is proved in
`SeparableClosed` (`Matrix.isClosed_setOf_isSeparableMatrix`), and with it `IsSeparableLimit ρ`
is the same as `IsSeparableMatrix ρ` (`Matrix.isSeparableLimit_iff`). This file and
`SeparableBelow` keep the two notions apart and work with `IsSeparableLimit`.
-/

set_option linter.unusedSectionVars false

open scoped Kronecker ComplexOrder Topology
open Matrix Filter

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A nonnegative combination of Kronecker products of positive semidefinite matrices over any
finite index type is separable. -/
theorem IsSeparableMatrix.of_sum {ι : Type*} [Fintype ι] (p : ι → ℝ) (A : ι → Matrix m m ℂ)
    (B : ι → Matrix n n ℂ) (hp : ∀ i, 0 ≤ p i) (hA : ∀ i, (A i).PosSemidef)
    (hB : ∀ i, (B i).PosSemidef) : IsSeparableMatrix (∑ i, p i • (A i ⊗ₖ B i)) := by
  refine ⟨Fintype.card ι, fun i => p ((Fintype.equivFin ι).symm i),
    fun i => A ((Fintype.equivFin ι).symm i), fun i => B ((Fintype.equivFin ι).symm i),
    fun i => hp _, fun i => hA _, fun i => hB _, ?_⟩
  exact (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => p i • (A i ⊗ₖ B i)).symm

/-- **The entrywise product of two separable matrices is separable.** -/
theorem IsSeparableMatrix.hadamard {ρ σ : Matrix (m × n) (m × n) ℂ} (hρ : IsSeparableMatrix ρ)
    (hσ : IsSeparableMatrix σ) : IsSeparableMatrix (ρ ⊙ σ) := by
  obtain ⟨k, p, A, B, hp, hA, hB, rfl⟩ := hρ
  obtain ⟨l, q, A', B', hq, hA', hB', rfl⟩ := hσ
  convert IsSeparableMatrix.of_sum (ι := Fin k × Fin l) (fun i => p i.1 * q i.2)
    (fun i => A i.1 ⊙ A' i.2) (fun i => B i.1 ⊙ B' i.2) (fun i => mul_nonneg (hp _) (hq _))
    (fun i => (hA _).hadamard (hA' _)) (fun i => (hB _).hadamard (hB' _)) using 1
  ext x y
  simp only [hadamard_apply, sum_apply, smul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum, Complex.real_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- A product of local rank-one factors is separable. -/
theorem IsSeparableMatrix.rankOne (f : m → ℂ) (g : n → ℂ) :
    IsSeparableMatrix (of fun x y : m × n => f x.1 * star (f y.1) * (g x.2 * star (g y.2))) := by
  convert IsSeparableMatrix.kronecker (posSemidef_vecMulVec_self_star f)
    (posSemidef_vecMulVec_self_star g) using 1
  ext x y
  simp [vecMulVec_apply]

/-- The all-ones matrix is separable. -/
theorem IsSeparableMatrix.ones :
    IsSeparableMatrix (of fun _ _ => 1 : Matrix (m × n) (m × n) ℂ) := by
  convert IsSeparableMatrix.rankOne (m := m) (n := n) 1 1 using 1
  ext x y
  simp

/-- Entrywise powers of a separable matrix are separable. -/
theorem IsSeparableMatrix.hadamardPow {ρ : Matrix (m × n) (m × n) ℂ} (h : IsSeparableMatrix ρ)
    (k : ℕ) : IsSeparableMatrix (ρ.hadamardPow k) := by
  induction k with
  | zero =>
    convert IsSeparableMatrix.ones (m := m) (n := n) using 1
    ext x y
    simp
  | succ k ih => rw [hadamardPow_succ]; exact ih.hadamard h

/-- `ρ` lies in the closure of the set of separable matrices (entrywise topology). Equal to
separability because the separable cone is closed (`SeparableClosed`). -/
def IsSeparableLimit (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ρ ∈ closure {σ : Matrix (m × n) (m × n) ℂ | IsSeparableMatrix σ}

/-- A separable matrix is a limit of separable matrices. -/
theorem IsSeparableMatrix.isSeparableLimit {ρ : Matrix (m × n) (m × n) ℂ}
    (h : IsSeparableMatrix ρ) : IsSeparableLimit ρ :=
  subset_closure h

/-- An entrywise limit of a sequence of separable matrices is a limit of separable matrices. -/
theorem IsSeparableLimit.of_tendsto {ρ : Matrix (m × n) (m × n) ℂ}
    {F : ℕ → Matrix (m × n) (m × n) ℂ} (hF : ∀ N, IsSeparableMatrix (F N))
    (h : ∀ x y, Tendsto (fun N => F N x y) atTop (𝓝 (ρ x y))) : IsSeparableLimit ρ :=
  mem_closure_of_tendsto (tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => h x y)
    (Eventually.of_forall hF)

/-- The closure definition is the sequence definition: `ρ` is a limit of separable matrices if
and only if some sequence of separable matrices converges to it entry by entry. -/
theorem isSeparableLimit_iff_seq {ρ : Matrix (m × n) (m × n) ℂ} :
    IsSeparableLimit ρ ↔ ∃ F : ℕ → Matrix (m × n) (m × n) ℂ,
      (∀ N, IsSeparableMatrix (F N)) ∧ ∀ x y, Tendsto (fun N => F N x y) atTop (𝓝 (ρ x y)) := by
  have : FrechetUrysohnSpace (Matrix (m × n) (m × n) ℂ) :=
    inferInstanceAs (FrechetUrysohnSpace (m × n → m × n → ℂ))
  constructor
  · intro h
    obtain ⟨F, hF, hlim⟩ := mem_closure_iff_seq_limit.mp h
    exact ⟨F, hF, fun x y => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim x) y⟩
  · rintro ⟨F, hF, hlim⟩
    exact IsSeparableLimit.of_tendsto hF hlim

/-- A limit of separable matrices is positive semidefinite. -/
theorem IsSeparableLimit.posSemidef {ρ : Matrix (m × n) (m × n) ℂ} (h : IsSeparableLimit ρ) :
    ρ.PosSemidef :=
  closure_minimal (fun _ hσ => IsSeparableMatrix.posSemidef hσ) posSemidef_is_closed h

/-- The partial transpose of a limit of separable matrices is a limit of separable matrices. -/
theorem IsSeparableLimit.partialTranspose {ρ : Matrix (m × n) (m × n) ℂ}
    (h : IsSeparableLimit ρ) : IsSeparableLimit (partialTranspose ρ) :=
  map_mem_closure
    (continuous_matrix fun x y => continuous_id.matrix_elem (x.1, y.2) (y.1, x.2)) h
    fun _ hσ => IsSeparableMatrix.partialTranspose hσ

/-- A limit of separable matrices has a positive semidefinite partial transpose. -/
theorem IsSeparableLimit.partialTranspose_posSemidef {ρ : Matrix (m × n) (m × n) ℂ}
    (h : IsSeparableLimit ρ) : (Matrix.partialTranspose ρ).PosSemidef :=
  h.partialTranspose.posSemidef

/-- The entrywise product of two limits of separable matrices is a limit of separable
matrices. -/
theorem IsSeparableLimit.hadamard {ρ σ : Matrix (m × n) (m × n) ℂ} (hρ : IsSeparableLimit ρ)
    (hσ : IsSeparableLimit σ) : IsSeparableLimit (ρ ⊙ σ) :=
  map_mem_closure₂ (f := fun ρ σ : Matrix (m × n) (m × n) ℂ => ρ ⊙ σ)
    (continuous_matrix fun x y =>
      (continuous_fst.matrix_elem x y).mul (continuous_snd.matrix_elem x y))
    hρ hσ fun _ ha _ hb => IsSeparableMatrix.hadamard ha hb

/-- A finite entrywise product of limits of separable matrices is a limit of separable
matrices. -/
theorem IsSeparableLimit.prod {κ : Type*} (S : Finset κ) (K : κ → Matrix (m × n) (m × n) ℂ)
    (hK : ∀ i ∈ S, IsSeparableLimit (K i)) :
    IsSeparableLimit (of fun x y => ∏ i ∈ S, K i x y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (IsSeparableMatrix.ones (m := m) (n := n)).isSeparableLimit
  | insert a S ha ih =>
    convert (hK a (Finset.mem_insert_self a S)).hadamard
      (ih fun i hi => hK i (Finset.mem_insert_of_mem hi)) using 1
    ext x y
    simp [Finset.prod_insert ha]

/-- The entrywise evolution of a limit of separable matrices by a multiplier that is a limit of
separable matrices is a limit of separable matrices. -/
theorem IsSeparableLimit.evolve {ρ Λ : Matrix (m × n) (m × n) ℂ} {t : ℝ}
    (hρ : IsSeparableLimit ρ)
    (hΛ : IsSeparableLimit (of fun x y => Complex.exp (t * Λ x y))) :
    IsSeparableLimit (evolve ρ Λ t) :=
  hρ.hadamard hΛ

end Matrix

#print axioms Matrix.IsSeparableMatrix.hadamard
#print axioms Matrix.IsSeparableMatrix.hadamardPow
#print axioms Matrix.isSeparableLimit_iff_seq
#print axioms Matrix.IsSeparableLimit.posSemidef
#print axioms Matrix.IsSeparableLimit.partialTranspose_posSemidef
#print axioms Matrix.IsSeparableLimit.hadamard
#print axioms Matrix.IsSeparableLimit.prod
#print axioms Matrix.IsSeparableLimit.evolve
