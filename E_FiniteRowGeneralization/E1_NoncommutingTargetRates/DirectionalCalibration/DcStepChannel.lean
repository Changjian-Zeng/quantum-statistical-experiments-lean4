import RowLists
import LayerRepair

namespace DirectionalCalibration
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped Kronecker ComplexOrder MatrixOrder
variable {I J T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem factor_swap (A : T → Sq I) (B : T → Sq J) :
    Exact (fun i => A i ⊗ₖ B i) (fun i => B i ⊗ₖ A i) := by
  obtain ⟨Φ,hΦ⟩ := (common_relabel_iff (Equiv.refl _) (Equiv.prodComm J I) _ _).mp
    (exact_id (fun i => A i ⊗ₖ B i))
  refine ⟨Φ,fun i => (hΦ i).trans ?_⟩
  ext x y
  simp [kroneckerMap_apply,mul_comm]

theorem flag_state (a : I) : IsQuantumState (Matrix.single a a (1 : ℂ)) := by
  have h := posSemidef_conjTranspose_mul_self (Matrix.single a a (1 : ℂ))
  refine ⟨by simpa [Matrix.single_mul_single_same] using h,?_⟩
  simp [Matrix.trace,Matrix.diag,Matrix.single_apply]

variable [Fintype T] [DecidableEq T]
local notation "Q" => Unit ⊕ T
local notation "D" => (fun p : (Unit ⊕ T) → ℝ => Matrix.diagonal fun a => (p a : ℂ))
local notation "F" => (Matrix.single (Sum.inl () : Unit ⊕ T) (Sum.inl ()) (1 : ℂ))

theorem consume_flag (V : T → Sq J) (p : T → (Unit ⊕ T) → ℝ)
    (W : T → Sq ((Unit ⊕ T) × J)) (hv : ∀ i, IsQuantumState (V i))
    (hw : ∀ t, IsQuantumState (W t)) :
    Exact (fun i => D (p i) ⊗ₖ V i) (fun i =>
      p i (.inl ()) • (F ⊗ₖ V i) + ∑ t, (p i (.inr t) : ℂ) • W t) := by
  choose R hR using (fun t => constant_state_channel J (W t) (hw t))
  obtain ⟨L,hL⟩ := exact_trans (append_state V (flag_state (Sum.inl () : Q)))
    (factor_swap V (fun _ => F))
  let M : Q → CPTPMap J (Q × J) := Sum.elim (fun _ => L) R
  obtain ⟨Φ,hΦ⟩ := RowLists.controlled M
  refine exact_trans (factor_swap (fun i => D (p i)) V) ⟨Φ,fun i => ?_⟩
  rw [hΦ,Fintype.sum_sum_type,Fintype.sum_unique]
  simp only [diagonal_apply_eq,M,Sum.elim_inl,Sum.elim_inr,hR,(hv i).2,one_smul,hL]
  congr 1

theorem calibration_step (V Y : T → Sq J) (p p' : T → (Unit ⊕ T) → ℝ) (δ : ℝ)
    (W : T → Sq ((Unit ⊕ T) × J)) (hv : ∀ i, IsQuantumState (V i))
    (hw : ∀ t, IsQuantumState (W t)) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (h : ∀ i, (1-δ) • (D (p i) ⊗ₖ V i) +
      δ • (p i (.inl ()) • (F ⊗ₖ V i) + ∑ t, (p i (.inr t) : ℂ) • W t) =
        D (p' i) ⊗ₖ Y i) :
    Exact (fun i => D (p i) ⊗ₖ V i) (fun i => D (p' i) ⊗ₖ Y i) := by
  obtain ⟨Φ,hΦ⟩ := consume_flag V p W hv hw
  obtain ⟨Ψ,hΨ⟩ := RowEmission.combine (CPTPMap.id _) Φ
    (sub_nonneg.mpr hδ') hδ (sub_add_cancel _ _)
  refine ⟨Ψ,fun i => ?_⟩
  rw [hΨ,CPTPMap.id_apply,hΦ,h]

end DirectionalCalibration
