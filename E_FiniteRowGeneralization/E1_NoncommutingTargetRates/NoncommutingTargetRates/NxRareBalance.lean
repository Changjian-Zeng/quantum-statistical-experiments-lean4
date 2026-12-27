import NxRareAction
import NxRareDelta

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert SupportCompletion CentralTargetRates
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m l : ℕ} {U Q D : Type} [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype D] [DecidableEq D] {γ b : ℝ}

local notation "W" => Fin m → U ⊕ Q
local notation "R" => Register m l Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "H" => Space m U R
local notation "S" => Sparse m l U Q
local notation "B" => BMat (Subtype.val : S → W)

scoped notation "RareCode" => (fun {m l : ℕ} {U Q : Type}
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    (u : U) (X : Sq (Sparse m l U Q)) =>
  ManyInset Q (BMat (sparseEncode u : Sparse m l U Q → Space m U (Register m l Q)) * X *
    (BMat (sparseEncode u : Sparse m l U Q → Space m U (Register m l Q)))ᴴ))

omit [Fintype D] [DecidableEq D] in
theorem rare_unit_sum {I : Type} [Fintype I] (f : I → Sq D) :
    (∑ i, f i) ⊗ₖ (1 : Sq Unit) = ∑ i, (f i ⊗ₖ (1 : Sq Unit)) := by
  ext ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩
  simp [Matrix.sum_apply]

theorem rare_balance_single (u : U) (γ : ℝ) (x y : S) :
    ActionMap (FloorSuper m U Q R γ) (RareCode u (single x y (1:ℂ))) =
      NoisePower m Q u γ ((B * single x y (1:ℂ) * (B)ᴴ) ⊗ₖ (1:Sq Unit)) := by
  change ActionMap (FloorSuper m U Q R γ) (BMat (manyIn Q : H → Space m (U ⊕ Q) R) *
    (BMat (sparseEncode u : S → H) * single x y (1:ℂ) * (BMat (sparseEncode u : S → H))ᴴ) *
    (BMat (manyIn Q : H → Space m (U ⊕ Q) R))ᴴ) = _
  rw [rare_bmat_unit,rare_bmat_unit,rare_bmat_unit,rare_unit_single]
  exact (rare_noise_single u γ x y).symm

theorem rare_balance_code (u : U) (γ : ℝ) (X : Sq S) :
    ActionMap (FloorSuper m U Q R γ) (RareCode u X) =
      NoisePower m Q u γ ((B * X * (B)ᴴ) ⊗ₖ (1:Sq Unit)) := by
  rw [← unit_expansion X]
  simp only [Matrix.mul_sum,Matrix.sum_mul,rare_unit_sum,map_sum,Matrix.mul_smul,
    Matrix.smul_mul,smul_kronecker,map_smul]
  exact sum_congr rfl fun i _ => congrArg (X i.1 i.2 • ·)
    (rare_balance_single u γ i.1 i.2)

variable {G E : Type} [Fintype G] [DecidableEq G] [Fintype E] {P : Matrix G G ℝ}

theorem rare_balance (u : U) (γ : ℝ)
    (hinv : IsUnit P.det) (p : G → E → ℝ) (F : G → E → CPTPMap W V)
    (hf : ∀ i j, sparseSafe l (F i j)) (i : G) {Ω : Sq W} (ho : IsQuantumState Ω)
    (hr : LinearMap.range Ω.mulVecLin ≤ rareSpace (FloorP U Q) m l) :
    let A := fun v j => DecodeGrid l u (F v j)
    ∃ X : Sq S, IsQuantumState X ∧ B * X * (B)ᴴ = Ω ∧ IsQuantumState (RareCode u X) ∧
      (∑ t, (P i t : ℂ) • ActionMap (FloorMix Q u γ (P⁻¹ t) p A) (RareCode u X)) +
        ∑ j, (p i j : ℂ) • (F i j).apply Ω =
          NoisePower m Q u γ (Ω ⊗ₖ (1:Sq Unit)) := by
  obtain ⟨X,hX,he⟩ := rare_factor ho hr
  refine ⟨X,hX,he,rare_encoded_state u hX,?_⟩
  rw [← he,← rare_balance_code]
  exact local_balance u γ hinv p F hf i X

end NoncommutingTargetRates
