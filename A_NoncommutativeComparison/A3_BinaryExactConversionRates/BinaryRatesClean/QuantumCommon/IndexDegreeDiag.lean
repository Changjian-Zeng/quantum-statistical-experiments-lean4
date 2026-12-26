import QuantumCommon.IndexDegreeGrid
import QuantumCommon.IndexDegreeKernel
import QuantumCommon.RootProfile

/-! One channel for both members of a positive diagonal pair. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {x z : ι → ℝ} {p q : κ → ℝ}

theorem indexDegree_diag_profile (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (diagLaw x) (diagLaw z) t =
      ∑ i, x i * Real.exp (Real.log (z i / x i) * t) := by
  have e (w : ι → ℝ) : diagLaw w = (1 : QCert.Sq ι) *
      diagonal (fun i => (w i : ℂ)) * (1 : QCert.Sq ι)ᴴ := by simp [diagLaw]
  rw [profile_eq isUnit_one (fun i => (hx i).le) (fun i => (hz i).le) (e x) (e z) ht,
    pressure]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sharedWeight, sharedRatio, hx i, hz i, colMass, mul_comm t]

/-- The logarithmic likelihood ratios are labels for simultaneous resampling of both rows. -/
theorem indexDegree_diag_of_weights (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    (h : ∀ u : ℝ, (∑ i with Real.log (z i / x i) = u, x i) =
       ∑ j with Real.log (q j / p j) = u, p j) :
    Exact (binaryRows (diagLaw x) (diagLaw z)) (binaryRows (diagLaw p) (diagLaw q)) := by
  obtain ⟨Φ,hΦ⟩ := indexDegree_channel x (fun i => Real.log (z i / x i))
    p (fun j => Real.log (q j / p j)) hx hp h
  have he {α : Type} {u v : α → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
      (fun i => u i * Real.exp (Real.log (v i / u i))) = v := by
    funext i
    rw [Real.exp_log (div_pos (hv i) (hu i)), mul_div_cancel₀ _ (hu i).ne']
  refine ⟨Φ, fun k => ?_⟩
  fin_cases k
  · change Φ.apply (diagLaw x) = diagLaw p
    simpa only [mul_one] using hΦ (fun _ => 1)
  · change Φ.apply (diagLaw z) = diagLaw q
    simpa only [he hx hz, he hp hq] using hΦ Real.exp

/-- Equality of the two profiles on the unit interval gives an ordinary exact channel. -/
theorem indexDegree_diag_exact (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1,
      commonProfile (diagLaw x) (diagLaw z) t = commonProfile (diagLaw p) (diagLaw q) t) :
    Exact (binaryRows (diagLaw x) (diagLaw z)) (binaryRows (diagLaw p) (diagLaw q)) := by
  refine indexDegree_diag_of_weights hx hz hp hq (indexSum_weight_eq_on_Icc x
    (fun i => Real.log (z i / x i)) p (fun j => Real.log (q j / p j)) ?_)
  intro t ht
  rw [← indexDegree_diag_profile hx hz ht, ← indexDegree_diag_profile hp hq ht, h t ht]

end QuantumCommon
