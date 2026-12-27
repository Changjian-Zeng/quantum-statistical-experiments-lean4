import DcTrace
import DcRange

namespace DirectionalCalibration
open QuantumCommon Matrix QCert BlockDiagMemory Filter Topology Finset
open scoped ComplexOrder MatrixOrder Kronecker
variable {T I J : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {X : T → Sq I} {Y V : T → Sq J}
local notation "Tag" => (Unit ⊕ T)
variable {m : T → (Unit ⊕ T) → ℝ} {u δ : ℝ} {Z : T → Sq J}
local notation "Miss" => (Matrix.single (Sum.inl () : Tag) (Sum.inl ()) (1 : ℂ))
local notation "Mat" => (Matrix T T ℝ)

local notation "Args" => (ℝ × ℝ × (T → Sq J))

omit [Fintype T] in
theorem win_cont (m : T → Tag → ℝ) :
    Continuous (fun u : ℝ => Win (Blend m u)) := by
  apply continuous_matrix
  intro i j
  simp only [Matrix.of_apply]
  fun_prop

omit [Fintype T] [Fintype J] [DecidableEq J] in
theorem row_cont (m : T → Tag → ℝ) (Y : T → Sq J) (i : T) :
    Continuous (fun x : Args => RowFix m Y x.1 x.2.1 x.2.2 i) := by
  apply continuous_matrix
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp only [kronecker_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    diagLaw,Matrix.diagonal_apply]
  split_ifs <;> fun_prop

omit [Fintype J] [DecidableEq J] in
theorem win_unit (m : T → Tag → ℝ) :
    ∀ᶠ x : Args in 𝓝 0, IsUnit (Win (Blend m x.1)).det := by
  have h : Continuous (fun x : Args => (Win (Blend m x.1)).det) :=
    ((win_cont m).comp continuous_fst).matrix_det
  have h₀ : (Win (Blend m (0 : Args).1)).det ≠ 0 := by
    change (Win (Blend m 0)).det ≠ 0
    rw [win_zero,det_one]
    exact one_ne_zero
  exact ((h.tendsto 0).eventually (eventually_ne_nhds h₀)).mono
    (fun _ hx => isUnit_iff_ne_zero.mpr hx)

omit [Fintype J] [DecidableEq J] in
theorem reset_limit (m : T → Tag → ℝ) (Y : T → Sq J) (i : T) :
    Tendsto (fun x : Args => ResetRows m Y x.1 x.2.1 x.2.2 i) (𝓝 0)
      (𝓝 (diagLaw (m i) ⊗ₖ Y i)) := by
  have hi : ContinuousAt (Ring.inverse : ℝ → ℝ) (1 : Mat).det := by
    rw [det_one,Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hw : Tendsto (fun x : Args => Win (Blend m x.1)) (𝓝 0) (𝓝 (1 : Mat)) := by
    rw [← win_zero m]
    exact ((win_cont m).comp continuous_fst).tendsto 0
  have hv := (continuousAt_matrix_inv _ hi).tendsto.comp hw
  have hf : Continuous (fun x : Mat × (T → Sq (Tag × J)) => reportMix x.1 x.2 i) := by
    simp only [reportMix]
    fun_prop
  have hg : Continuous (fun x : Args => RowFix m Y x.1 x.2.1 x.2.2) :=
    continuous_pi fun j => row_cont m Y j
  have hd := (hf.tendsto _).comp (hv.prodMk_nhds (hg.tendsto 0))
  have e : reportMix ((1 : Mat)⁻¹) (RowFix m Y 0 0 0) i = diagLaw (m i) ⊗ₖ Y i := by
    rw [inv_one,report_mix_id]
    simp
  rw [← e]
  exact hd

end DirectionalCalibration
