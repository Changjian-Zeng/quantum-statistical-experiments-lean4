import Mathlib.Analysis.MeanInequalities
import QuantumSpectral.LogDominance
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open Filter MeasureTheory
open scoped Topology

variable {I : Type} [Fintype I] [Nonempty I] {A : I → Space m} {C : Space m}

def GeometricDom (A : I → Space m) (C : Space m) : Prop :=
  ∃ w : I → ℝ, Prior w ∧
    ∀ n : ℕ, ∀ f : Space m → ℝ, Trial m n f → f C ≤ ∏ i, f (A i) ^ w i

omit [Nonempty I] in
private theorem prod_bound (v w : I → ℝ) (vn : ∀ i, 0 ≤ v i) (hw : Prior w)
    (h : ∀ δ : ℝ, 0 < δ → 0 ≤ ∑ i, w i * Real.log (v i + δ)) :
    1 ≤ ∏ i, v i ^ w i := by
  have c : Continuous (fun δ : ℝ => ∏ i, (v i + δ) ^ w i) :=
    continuous_finsetProd _ (fun i _ =>
      (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (hw.1 i)))
  have lim := c.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have le : ∀ᶠ δ : ℝ in 𝓝[>] 0, 1 ≤ ∏ i, (v i + δ) ^ w i := by
    filter_upwards [self_mem_nhdsWithin] with δ hd
    have b := Real.one_le_exp (h δ hd)
    rw [Real.exp_sum] at b
    exact b.trans_eq (Finset.prod_congr rfl fun i _ => by
      rw [Real.rpow_def_of_pos (add_pos_of_nonneg_of_pos (vn i) hd),mul_comm])
  simpa using ge_of_tendsto lim le

private theorem finite_log_weights (ha : ∀ i, (A i).PosSemidef) (h : TrialMax A C) :
    ∃ w : I → ℝ, Prior w ∧ ∀ v ∈ ratios A C, 1 ≤ ∏ i, v i ^ w i := by
  let _ : TopologicalSpace I := ⊥
  let _ : DiscreteTopology I := ⟨rfl⟩
  let _ : MeasurableSpace I := borel I
  let _ : BorelSpace I := ⟨rfl⟩
  obtain ⟨μ,law⟩ := (log_dominance (continuous_of_discreteTopology (f := A)) ha).mp h
  let w := fun i => (μ : Measure I).real {i}
  have ev (f : I → ℝ) : (∫ i, f i ∂(μ : Measure I)) = ∑ i, w i*f i := by
    simpa only [w, smul_eq_mul] using integral_fintype
      (μ := (μ : Measure I)) (f := f) (Integrable.of_finite)
  have norm : Prior w := by
    refine ⟨fun i => measureReal_nonneg,?_⟩
    simpa using (ev (fun _ => 1)).symm
  refine ⟨w,norm,fun v hv => prod_bound v w (ratio_nn ha v hv) norm ?_⟩
  intro δ hd
  exact (law _ hv δ hd).trans_eq (ev _)

theorem geometric_of_max (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef)
    (h : TrialMax A C) : GeometricDom A C := by
  obtain ⟨w,hw,b⟩ := finite_log_weights ha h
  refine ⟨w,hw,fun n f hf => ?_⟩
  rcases (hf.nonneg hc).eq_or_lt with e|pos
  · rw [← e]
    exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hf.nonneg (ha i)) _
  have l := b (fun i => f (A i)/f C) ⟨n,f,hf,pos,fun _ => rfl⟩
  simp only [Real.div_rpow (hf.nonneg (ha _)) pos.le,Finset.prod_div_distrib] at l
  have eq : (∏ i, f C ^ w i) = f C := by
    simp_rw [Real.rpow_def_of_pos pos]
    rw [← Real.exp_sum,← Finset.mul_sum,hw.2,mul_one,Real.exp_log pos]
  rw [eq] at l
  exact (one_le_div pos).mp l

theorem geometric_iff (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef) :
    GeometricDom A C ↔ TrialMax A C := by
  refine ⟨?_,geometric_of_max ha hc⟩
  rintro ⟨w,hw,h⟩ n f hf
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => f (A i)) Finset.univ_nonempty
  refine ⟨i, (h n f hf).trans ?_⟩
  apply (Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun i => f (A i))
    (fun i _ => hw.1 i) hw.2 (fun i _ => hf.nonneg (ha i))).trans
  calc
    _ ≤ ∑ j, w j * f (A i) :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (hw.1 j)
    _ = _ := by rw [← Finset.sum_mul,hw.2,one_mul]

end QuantumSpectral
