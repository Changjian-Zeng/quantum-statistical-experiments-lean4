import NxRareBalance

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


variable {G E : Type} [Fintype G] [DecidableEq G] [Fintype E] {P : Matrix G G ℝ}

theorem rare_layer (u : U) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hinv : IsUnit P.det) (p : G → E → ℝ) (F : G → E → CPTPMap W V)
    (hf : ∀ i j, sparseSafe l (F i j)) (i : G)
    {A : Sq (U ⊕ Q)} {Ω : Sq W} (ha : IsQuantumState A) (ho : IsQuantumState Ω)
    (hr : LinearMap.range Ω.mulVecLin ≤ rareSpace (FloorP U Q) m l)
    (hc : SplitCost (Ω - tensorPowerMat A m) b) :
    let M := fun v j => DecodeGrid l u (F v j)
    ∃ X : Sq S, IsQuantumState X ∧ B * X * (B)ᴴ = Ω ∧ IsQuantumState (RareCode u X) ∧
    let Z := ManySpace m Unit (NoiseMap Q u γ A) -
      ((∑ t, (P i t : ℂ) • ActionMap (FloorMix Q u γ (P⁻¹ t) p M) (RareCode u X)) +
        ∑ j, (p i j : ℂ) • (F i j).apply Ω)
    ManySpace m Unit (FloorP U Q) * Z = Z ∧ Zᴴ = Z ∧ Z.trace = 0 ∧ ‖Z‖ ≤ b := by
  obtain ⟨X,hX,hΩ,hZ,hbal⟩ := rare_balance u γ hinv p F hf i ho hr
  refine ⟨X,hX,hΩ,hZ,?_⟩
  rw [hbal]
  exact rare_delta u hg hg' ha ho hc

end NoncommutingTargetRates
