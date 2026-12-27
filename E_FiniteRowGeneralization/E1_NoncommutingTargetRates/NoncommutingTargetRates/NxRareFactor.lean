import NxRareSpace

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

theorem rare_factor_aux {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix J I ℂ) (hm : Mᴴ*M = 1) {A : Sq J}
    (ha : IsQuantumState A) (hr : LinearMap.range A.mulVecLin ≤ LinearMap.range M.mulVecLin) :
    IsQuantumState (Mᴴ * A * M) ∧ M * (Mᴴ * A * M) * Mᴴ = A := by
  have hl : M * Mᴴ * A = A := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨y,hy⟩ := hr (show A *ᵥ x ∈ LinearMap.range A.mulVecLin from ⟨x,rfl⟩)
    rw [mulVecLin_apply] at hy
    rw [← hy,Matrix.mulVec_mulVec,Matrix.mul_assoc,hm,Matrix.mul_one]
  have hh := congrArg Matrix.conjTranspose hl
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,ha.1.1.eq] at hh
  refine ⟨⟨ha.1.conjTranspose_mul_mul_same _,?_⟩,?_⟩
  · rw [trace_mul_cycle,hl,ha.2]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hl,Matrix.mul_assoc,hh]

theorem rare_factor {Ω : Sq W} (ho : IsQuantumState Ω)
    (hr : LinearMap.range Ω.mulVecLin ≤ rareSpace (FloorP U Q) m l) :
    ∃ X : Sq S, IsQuantumState X ∧ B * X * (B)ᴴ = Ω := by
  rw [rare_space_eq] at hr
  exact ⟨_,rare_factor_aux (B) (bmat_gram Subtype.val_injective) ho hr⟩

theorem rare_encoded_state (u : U) {X : Sq S} (hx : IsQuantumState X) :
    IsQuantumState (ManyInset Q (BMat (sparseEncode u : S → H) * X *
      (BMat (sparseEncode u : S → H))ᴴ)) := by
  let W₀ := BMat (sparseEncode u : S → H)
  let V₀ := BMat (manyIn Q : H → Space m (U ⊕ Q) R)
  have hw : W₀ᴴ * W₀ = 1 := bmat_gram (sparseEncode_injective u)
  have hv : V₀ᴴ * V₀ = 1 := bmat_gram (many_injective Q)
  change IsQuantumState (V₀ * (W₀ * X * W₀ᴴ) * V₀ᴴ)
  refine ⟨(hx.1.mul_mul_conjTranspose_same W₀).mul_mul_conjTranspose_same V₀,?_⟩
  rw [trace_mul_cycle,hv,Matrix.one_mul,trace_mul_cycle,hw,Matrix.one_mul,hx.2]

end NoncommutingTargetRates
