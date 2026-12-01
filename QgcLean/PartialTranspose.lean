import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Basic.Complex.Basic

/-!
# Partial transpose

For a complex matrix `ρ` indexed by a product type `m × n` (an operator on a bipartite system),
`Matrix.partialTranspose ρ` is the transpose on the second factor:
`(partialTranspose ρ) (a, b) (a', b') = ρ (a, b') (a', b)`.

Proved here, in plain words:

* the partial transpose is linear over `ℂ` (it respects zero, sums, differences, scalar
  multiples and finite sums); it is bundled as a linear map `partialTransposeLin`;
* applying it twice gives the matrix back (`partialTranspose_partialTranspose`);
* on a Kronecker product it transposes the second factor
  (`partialTranspose_kronecker : partialTranspose (A ⊗ₖ B) = A ⊗ₖ Bᵀ`);
* it commutes with the conjugate transpose, so it maps Hermitian matrices to Hermitian matrices.
-/

open scoped Kronecker

namespace Matrix

variable {m n : Type*}

/-- Transpose on the second tensor factor of a matrix indexed by `m × n`. -/
def partialTranspose (ρ : Matrix (m × n) (m × n) ℂ) : Matrix (m × n) (m × n) ℂ :=
  Matrix.of fun x y => ρ (x.1, y.2) (y.1, x.2)

@[simp]
theorem partialTranspose_apply (ρ : Matrix (m × n) (m × n) ℂ) (a a' : m) (b b' : n) :
    partialTranspose ρ (a, b) (a', b') = ρ (a, b') (a', b) :=
  rfl

@[simp]
theorem partialTranspose_zero : partialTranspose (0 : Matrix (m × n) (m × n) ℂ) = 0 :=
  rfl

theorem partialTranspose_add (ρ σ : Matrix (m × n) (m × n) ℂ) :
    partialTranspose (ρ + σ) = partialTranspose ρ + partialTranspose σ :=
  rfl

theorem partialTranspose_sub (ρ σ : Matrix (m × n) (m × n) ℂ) :
    partialTranspose (ρ - σ) = partialTranspose ρ - partialTranspose σ :=
  rfl

theorem partialTranspose_neg (ρ : Matrix (m × n) (m × n) ℂ) :
    partialTranspose (-ρ) = -partialTranspose ρ :=
  rfl

/-- Scalar multiples, for complex scalars and equally for real ones. -/
theorem partialTranspose_smul {R : Type*} [SMul R ℂ] (c : R) (ρ : Matrix (m × n) (m × n) ℂ) :
    partialTranspose (c • ρ) = c • partialTranspose ρ :=
  rfl

/-- The partial transpose as a `ℂ`-linear map. -/
def partialTransposeLin : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun := partialTranspose
  map_add' := partialTranspose_add
  map_smul' := partialTranspose_smul

@[simp]
theorem partialTransposeLin_apply (ρ : Matrix (m × n) (m × n) ℂ) :
    partialTransposeLin ρ = partialTranspose ρ :=
  rfl

theorem partialTranspose_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (m × n) (m × n) ℂ) :
    partialTranspose (∑ i ∈ s, f i) = ∑ i ∈ s, partialTranspose (f i) :=
  map_sum partialTransposeLin f s

/-- The partial transpose is an involution. -/
@[simp]
theorem partialTranspose_partialTranspose (ρ : Matrix (m × n) (m × n) ℂ) :
    partialTranspose (partialTranspose ρ) = ρ :=
  rfl

theorem partialTranspose_involutive :
    Function.Involutive (partialTranspose : Matrix (m × n) (m × n) ℂ → _) :=
  partialTranspose_partialTranspose

/-- On a Kronecker product the partial transpose transposes the second factor. -/
theorem partialTranspose_kronecker (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTranspose (A ⊗ₖ B) = A ⊗ₖ Bᵀ :=
  rfl

/-- The partial transpose commutes with the conjugate transpose. -/
theorem partialTranspose_conjTranspose (ρ : Matrix (m × n) (m × n) ℂ) :
    partialTranspose ρᴴ = (partialTranspose ρ)ᴴ :=
  rfl

/-- The partial transpose of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.partialTranspose {ρ : Matrix (m × n) (m × n) ℂ} (h : ρ.IsHermitian) :
    (partialTranspose ρ).IsHermitian := by
  unfold IsHermitian at h ⊢
  rw [← partialTranspose_conjTranspose, h]

end Matrix

#print axioms Matrix.partialTranspose_sum
#print axioms Matrix.partialTranspose_partialTranspose
#print axioms Matrix.partialTranspose_kronecker
#print axioms Matrix.IsHermitian.partialTranspose
