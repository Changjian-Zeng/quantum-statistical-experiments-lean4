import NonorthogonalBalancing
import SpcModes
import NcCostBase
import QuantumCommon.KrausRange

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open NonorthogonalBalancing SupportCompletion CentralTargetRates Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {m l b g s t K : ℕ} {D T I J : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {P Y : T → Sq D} {μ ρ α r δ τ : ℝ}
local notation "W" => Fin m → D
local notation "Side" => Fin b → D

def SuppliedAt (P Y : T → Sq D) (m l b g : ℕ) : Prop :=
  ∃ Φ : CPTPMap (Space m D (Fin b → D)) (Fin m → D),
    krausDegree g Φ.toCPMap ∧ ∀ k i (X : Sq (Fin m → D)),
      LinearMap.range X.mulVecLin ≤ rareSpace (P i) m l →
      Tens m (P i) * Φ.kraus k * (X ⊗ₖ Tens b (Y i)) = Φ.kraus k * (X ⊗ₖ Tens b (Y i))

def Supplied (P Y : T → Sq D) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ δ*m →
    ∃ b g : ℕ, (b:ℝ) ≤ ρ*m ∧ (g:ℝ) ≤ ρ*m ∧ SuppliedAt P Y m l b g

theorem supplied_cut (Φ : CPTPMap (Space m D Side) W) (hg : krausDegree g Φ.toCPMap)
    (h : ∀ k i, Tens m (P i) * Φ.kraus k * (RareProj (P i) m l ⊗ₖ Tens b (Y i)) =
      Φ.kraus k * (RareProj (P i) m l ⊗ₖ Tens b (Y i))) : SuppliedAt P Y m l b g := by
  refine ⟨Φ,hg,fun k i X hx => ?_⟩
  obtain ⟨_,he,hr⟩ := ortho_spec (rareSpace (P i) m l)
  rw [← hr] at hx
  have hf : RareProj (P i) m l * X = X := projection_mul_of_le he hx
  have hz := congrArg (· * (X ⊗ₖ (1:Sq Side))) (h k i)
  dsimp only at hz
  rw [Matrix.mul_assoc _ (_ ⊗ₖ _),Matrix.mul_assoc _ (_ ⊗ₖ _),
    ← mul_kronecker_mul,hf,Matrix.mul_one] at hz
  exact hz

theorem zero_factor (Φ : CPTPMap I J) {Z : Sq I} (hz : Z.PosSemidef)
    (k : Fin Φ.krausLen) : ∃ V : Matrix J I ℂ, Φ.kraus k * Z = Φ.apply Z * V := by
  have h (i : I) : ∃ x : J → ℂ, Φ.apply Z *ᵥ x = (Φ.kraus k * Z).col i := by
    rw [← Matrix.mulVec_single_one,← Matrix.mulVec_mulVec]
    exact kraus_mem_range Φ hz k ⟨_,rfl⟩
  choose v hv using h
  exact ⟨Matrix.of fun i j => v j i, Matrix.ext fun i j => (congrFun (hv j) i).symm⟩

omit [Fintype D] in
theorem zero_degree_mono (h : s ≤ g) : degreeSpace D m s ≤ degreeSpace D m g := by
  apply Submodule.span_mono
  rintro M ⟨a,ha,hM⟩
  exact ⟨a,ha.trans h,hM⟩

end NoncommutingTargetRates
