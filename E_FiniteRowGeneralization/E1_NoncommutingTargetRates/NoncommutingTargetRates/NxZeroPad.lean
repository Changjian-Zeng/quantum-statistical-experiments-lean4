import NxZeroPre
import CtTrimFinal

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

theorem zero_cut (h : SuppliedAt P Y m l b g) :
    ∃ Φ : CPTPMap (Space m D Side) W, krausDegree g Φ.toCPMap ∧
      ∀ k i, Tens m (P i) * Φ.kraus k * (RareProj (P i) m l ⊗ₖ Tens b (Y i)) =
        Φ.kraus k * (RareProj (P i) m l ⊗ₖ Tens b (Y i)) := by
  obtain ⟨Φ,hg,hf⟩ := h
  exact ⟨Φ,hg,fun k i => hf k i _ (ortho_spec (rareSpace (P i) m l)).2.2.le⟩

theorem SuppliedAt.pad (h : SuppliedAt P Y m l b g) (hy : ∀ i, IsQuantumState (Y i))
    (hb : b ≤ s) (hg : g ≤ t) :
    SuppliedAt P Y m l s t := by
  obtain ⟨Φ,hg',hf⟩ := zero_cut h
  obtain ⟨F,hd,hF⟩ := zero_side_pre Φ hg' (fun i => Tens m (P i))
    (fun i => RareProj (P i) m l) (fun i => Tens b (Y i)) (fun i => Tens s (Y i))
    (fun i => (tensorPowerMat_isQuantumState (hy i) s).1) hf
    (discard_power Y (fun i => (hy i).2) hb)
  exact supplied_cut F (fun k j => zero_degree_mono hg (hd k j)) hF

theorem zero_split (Y : T → Sq D) (K b g : ℕ) :
    Exact (fun i => Tens (K+b+2*g) (Y i))
      (fun i => Tens K (Y i) ⊗ₖ (Tens b (Y i) ⊗ₖ Tens (2*g) (Y i))) := by
  rw [Nat.add_assoc]
  exact trim_parallel (X := Y) (r := K) (exact_id _)
    (trim_parallel (X := Y) (r := b) (n := 2*g) (exact_id _) (exact_id _))

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [DecidableEq D] [Fintype D] in
theorem zero_reorder {H : Type} (A : Sq I) (X : Sq W) (B : Sq J) (Z : Sq H) :
    (A ⊗ₖ ((X ⊗ₖ B) ⊗ₖ Z)).submatrix (balOrd _ _ _ _) (balOrd _ _ _ _) =
      X ⊗ₖ (A ⊗ₖ (B ⊗ₖ Z)) := by
  ext
  simp only [submatrix_apply,kroneckerMap_apply,balOrd,Equiv.coe_fn_mk]
  ring

end NoncommutingTargetRates
