import QgcLean.PartialTranspose
import Mathlib.Analysis.Matrix.Order

/-!
# Separable matrices have a positive partial transpose (the Peres direction)

A complex matrix `ρ` indexed by `m × n` is called separable (`Matrix.IsSeparableMatrix`) when it
is a finite sum `∑ i, p i • (A i ⊗ₖ B i)` with nonnegative real weights `p i` and positive
semidefinite matrices `A i` (on `m`) and `B i` (on `n`). No trace normalisation is imposed: this
is the cone of separable operators, of which the separable density matrices are the trace-one
elements.

Proved here, in plain words:

* a separable matrix is positive semidefinite (`IsSeparableMatrix.posSemidef`);
* the partial transpose of a separable matrix is again separable
  (`IsSeparableMatrix.partialTranspose`);
* hence the partial transpose of a separable matrix is positive semidefinite
  (`IsSeparableMatrix.partialTranspose_posSemidef`), which is the Peres criterion in the
  direction "separable implies positive partial transpose";
* contrapositive form: a matrix whose partial transpose is not positive semidefinite is not
  separable (`not_isSeparableMatrix_of_not_posSemidef_partialTranspose`).
-/

-- The index-type instances are stated once for the whole file, as in the physics; not every
-- lemma needs all of them.
set_option linter.unusedSectionVars false

open scoped Kronecker ComplexOrder

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- `ρ` is a finite nonnegative combination of Kronecker products of positive semidefinite
matrices. -/
def IsSeparableMatrix (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (A : Fin k → Matrix m m ℂ) (B : Fin k → Matrix n n ℂ),
    (∀ i, 0 ≤ p i) ∧ (∀ i, (A i).PosSemidef) ∧ (∀ i, (B i).PosSemidef) ∧
      ρ = ∑ i, p i • (A i ⊗ₖ B i)

/-- A Kronecker product of positive semidefinite matrices is separable. -/
theorem IsSeparableMatrix.kronecker {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : IsSeparableMatrix (A ⊗ₖ B) :=
  ⟨1, fun _ => 1, fun _ => A, fun _ => B, fun _ => zero_le_one, fun _ => hA, fun _ => hB,
    by simp⟩

/-- A separable matrix is positive semidefinite. -/
theorem IsSeparableMatrix.posSemidef {ρ : Matrix (m × n) (m × n) ℂ}
    (h : IsSeparableMatrix ρ) : ρ.PosSemidef := by
  obtain ⟨k, p, A, B, hp, hA, hB, rfl⟩ := h
  exact posSemidef_sum _ fun i _ => ((hA i).kronecker (hB i)).smul (hp i)

/-- The partial transpose of a separable matrix is separable. -/
theorem IsSeparableMatrix.partialTranspose {ρ : Matrix (m × n) (m × n) ℂ}
    (h : IsSeparableMatrix ρ) : IsSeparableMatrix (partialTranspose ρ) := by
  obtain ⟨k, p, A, B, hp, hA, hB, rfl⟩ := h
  refine ⟨k, p, A, fun i => (B i)ᵀ, hp, hA, fun i => (hB i).transpose, ?_⟩
  simp [partialTranspose_sum, partialTranspose_smul, partialTranspose_kronecker]

/-- **Peres criterion, necessary direction**: a separable matrix has a positive semidefinite
partial transpose. -/
theorem IsSeparableMatrix.partialTranspose_posSemidef {ρ : Matrix (m × n) (m × n) ℂ}
    (h : IsSeparableMatrix ρ) : (Matrix.partialTranspose ρ).PosSemidef :=
  h.partialTranspose.posSemidef

/-- Contrapositive: a negative partial transpose certifies that the matrix is not separable. -/
theorem not_isSeparableMatrix_of_not_posSemidef_partialTranspose
    {ρ : Matrix (m × n) (m × n) ℂ} (h : ¬ (partialTranspose ρ).PosSemidef) :
    ¬ IsSeparableMatrix ρ :=
  fun hs => h hs.partialTranspose_posSemidef

end Matrix

#print axioms Matrix.IsSeparableMatrix.posSemidef
#print axioms Matrix.IsSeparableMatrix.partialTranspose
#print axioms Matrix.IsSeparableMatrix.partialTranspose_posSemidef
#print axioms Matrix.not_isSeparableMatrix_of_not_posSemidef_partialTranspose
