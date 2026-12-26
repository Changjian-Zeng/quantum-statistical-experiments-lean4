import QuantumFlags.RayFrames
import QuantumFlags.ClassicalReplacement
import QuantumFlags.SupportRange
import QuantumFlags.FrameBlocks

noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
variable {I O J R : Type*} [Fintype I] [DecidableEq I] [Fintype O]
  [Fintype J] [DecidableEq J] [Fintype R]
variable {H : Type*} [Fintype H] [DecidableEq H] [DecidableEq O]

/-- Finite pure components, mutually orthogonal between different occupied labels,
including across rows. The vectors at absent labels are unrestricted. -/
structure PureFlags (a b : J → ℝ) (x y : J → H → ℂ) : Prop where
  nonnegL : ∀ j, 0 ≤ a j
  nonnegR : ∀ j, 0 ≤ b j
  massL : ∑ j, a j = 1
  massR : ∑ j, b j = 1
  left : ∀ j k, 0 < a j → 0 < a k → rayInner (x j) (x k) = if j = k then 1 else 0
  right : ∀ j k, 0 < b j → 0 < b k → rayInner (y j) (y k) = if j = k then 1 else 0
  mixed : ∀ j k, 0 < a j → 0 < b k → j ≠ k → rayInner (x j) (y k) = 0
  common : ∃ j, 0 < a j ∧ 0 < b j ∧ rayInner (x j) (y j) ≠ 0

def occupied (a : J → ℝ) (x : J → H → ℂ) (j : J) : H → ℂ :=
  if 0 < a j then x j else 0

omit [DecidableEq J] [Fintype H] [DecidableEq H] in
theorem occupied_state (a : J → ℝ) (x : J → H → ℂ) (ha : ∀ j, 0 ≤ a j) :
    rayState a (occupied a x) = rayState a x := by
  unfold rayState
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases (ha j).eq_or_lt with e|e
  · simp [← e]
  · simp [occupied, e]

omit [Fintype J] [DecidableEq H] in
theorem occupied_orth (a : J → ℝ) (x : J → H → ℂ)
    (h : ∀ j k, 0 < a j → 0 < a k → rayInner (x j) (x k) = if j = k then 1 else 0)
    (j k : J) (hk : 0 < a k) :
    (rayOut O (occupied a x j))ᴴ * rayOut O (occupied a x k) =
      if j = k then 1 else 0 := by
  rw [rayOut_inner]
  by_cases e : j = k
  · subst j
    simp [occupied, hk, h k k hk hk]
  · by_cases hj : 0 < a j
    · simp [occupied, hj, hk, h j k hj hk, e]
    · simp [occupied, hj, hk, e, rayInner]

def branchMap (K : R → Matrix (H × O) (I × H) ℂ) (x : J → H → ℂ) (j : J) (r : R) :=
  K r * rayIn I (x j)

def outputFrame (O : Type*) [DecidableEq O] (x : J → H → ℂ) (j : J) :=
  rayOut O (x j)

def flagBlocks (K : R → Matrix (H × O) (I × H) ℂ) (x : J → H → ℂ)
    (j k : J) (r : R) := (outputFrame O x k)ᴴ * branchMap K x j r

omit [DecidableEq J] [Fintype J] [DecidableEq O] in
theorem branch_gram (K : R → Matrix (H × O) (I × H) ℂ)
    (tp : ∑ r, (K r)ᴴ * K r = 1) (x y : J → H → ℂ) (j : J) :
    ∑ r, (branchMap K x j r)ᴴ * branchMap K y j r =
      rayInner (x j) (y j) • (1 : Matrix I I ℂ) := by
  simp only [branchMap, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (K _)ᴴ (K _) (rayIn I (y j))]
  rw [← Matrix.mul_sum, ← Matrix.sum_mul, tp, Matrix.one_mul, rayIn_inner]

omit [DecidableEq J] [DecidableEq H] in
theorem expand_return (a : J → ℝ) (x : J → H → ℂ)
    (X : Matrix I I ℂ) (U : Matrix O O ℂ)
    (K : R → Matrix (H × O) (I × H) ℂ)
    (ret : (∑ r, K r * (X ⊗ₖ rayState a x) * (K r)ᴴ) = rayState a x ⊗ₖ U) :
    ∑ j, a j • (∑ r, branchMap K x j r * X * (branchMap K x j r)ᴴ) =
      ∑ k, a k • (outputFrame O x k * U * (outputFrame O x k)ᴴ) := by
  rw [rayIn_state, rayOut_state] at ret
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at ret
  rw [Finset.sum_comm] at ret
  simpa only [outputFrame, branchMap, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    Finset.smul_sum] using ret

end QuantumFlags
