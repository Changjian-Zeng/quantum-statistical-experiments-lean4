import QuantumCommon.IndexDegreeJoint
import QuantumCommon.IndexDegreeKernel

/-! Joint log likelihoods for finite families of strictly positive diagonal rows. -/
noncomputable section
namespace QuantumCommon
open BlockDiagMemory
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

/-- The anchor need not be one of the tested rows. -/
def indexDiagReading (w : ι → ℝ) (X : τ → ι → ℝ) (s : τ → ℝ) : ℝ :=
  ∑ i, w i * Real.exp (∑ t, s t * Real.log (X t i / w i))

variable [DecidableEq ι] [DecidableEq κ]
  {X : τ → ι → ℝ} {Y : τ → κ → ℝ} {w : ι → ℝ} {v : κ → ℝ} {δ : ℝ}

omit [Fintype ι] [Fintype τ] [DecidableEq ι] in
private theorem indexDegree_recover (hw : ∀ i, 0 < w i) (hx : ∀ t i, 0 < X t i) (t : τ) :
    (fun i => w i * Real.exp (Real.log (X t i / w i))) = X t := by
  funext i
  rw [Real.exp_log (div_pos (hx t i) (hw i)), mul_div_cancel₀ _ (hw i).ne']

/-- One channel acts on the anchor and all tested rows, regardless of repeated labels. -/
theorem indexDegree_joint_channel (hw : ∀ i, 0 < w i) (hv : ∀ j, 0 < v j)
    (hx : ∀ t i, 0 < X t i) (hy : ∀ t j, 0 < Y t j) (hδ : 0 < δ)
    (h : ∀ s : τ → ℝ, (∀ t, s t ∈ Set.Icc (0:ℝ) δ) →
       indexDiagReading w X s = indexDiagReading v Y s) :
    ∃ Φ : CPTPMap ι κ, Φ.apply (diagLaw w) = diagLaw v ∧
      ∀ t, Φ.apply (diagLaw (X t)) = diagLaw (Y t) := by
  let a := fun i t => Real.log (X t i / w i)
  let b := fun j t => Real.log (Y t j / v j)
  have he : ∀ x, (∑ i with a i = x, w i) = ∑ j with b j = x, v j := by
    apply indexSum_weight_eq_on_box w a v b hδ
    intro s hs
    simpa only [indexDiagReading, a, b, mul_comm] using h s hs
  obtain ⟨Φ,hΦ⟩ := indexDegree_channel w a v b hw hv he
  refine ⟨Φ, ?_, fun t => ?_⟩
  · simpa only [mul_one] using hΦ (fun _ => 1)
  · simpa only [a, b, indexDegree_recover hw hx t, indexDegree_recover hv hy t] using
      hΦ (fun x => Real.exp (x t))

theorem indexDegree_joint_exact (r : τ) (hx : ∀ t i, 0 < X t i) (hy : ∀ t j, 0 < Y t j)
    (hδ : 0 < δ) (h : ∀ s : τ → ℝ, (∀ t, s t ∈ Set.Icc (0:ℝ) δ) →
      indexDiagReading (X r) X s = indexDiagReading (Y r) Y s) :
    Exact (fun t => diagLaw (X t)) (fun t => diagLaw (Y t)) := by
  obtain ⟨Φ,_,he⟩ := indexDegree_joint_channel (hx r) (hy r) hx hy hδ h
  exact ⟨Φ, he⟩

end QuantumCommon
