import arc.UsePower

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Filter Set
open scoped MatrixOrder ComplexOrder Topology
variable {d : ℕ} {X S : Space d}

open MeasureTheory
variable {Y M : Space d}

theorem reg_bool_integral (μ : ProbabilityMeasure Bool) (g : Bool → ℝ) :
    (∫ b, g b ∂(μ : Measure Bool)) =
      (μ : Measure Bool).real {true} * g true + (μ : Measure Bool).real {false} * g false := by
  have c : Continuous g := continuous_of_discreteTopology
  rw [integral_fintype (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    Fintype.sum_bool,smul_eq_mul,smul_eq_mul]

theorem reg_bool_sum (μ : ProbabilityMeasure Bool) :
    (μ : Measure Bool).real {true} + (μ : Measure Bool).real {false} = 1 := by
  simpa only [integral_const,probReal_univ,one_smul,mul_one] using
    (reg_bool_integral μ (fun _ => 1)).symm

theorem reg_bool_product (μ : ProbabilityMeasure Bool) {v : Bool → ℝ}
    (h : ExactLog (μ : Measure Bool) v) :
    1 ≤ v true ^ (μ : Measure Bool).real {true} * v false ^ (μ : Measure Bool).real {false} := by
  have e (i : Bool) :
      v i ^ (μ : Measure Bool).real {i} = Real.exp ((μ : Measure Bool).real {i} * Real.log (v i)) := by
    by_cases l : (μ : Measure Bool) {i} = 0
    · simp [Measure.real,l]
    rw [Real.rpow_def_of_pos (ae_iff_of_countable.mp h.1 i l),mul_comm]
  rw [e,e,← Real.exp_add,Real.one_le_exp_iff]
  have b := h.2.2
  rw [reg_bool_integral μ] at b
  exact b

theorem reg_weight (px : X.PosSemidef) (py : Y.PosSemidef)
    (a : M ∈ bareRegion {X,Y}) :
    ∃ h ∈ Icc (0:ℝ) 1, ∀ n (f : Space d → ℝ), Trial d n f → f M ≤ f X ^ (1-h) * f Y ^ h := by
  let A : Bool → Space d := fun b => if b then X else Y
  have pa (i : Bool) : (A i).PosSemidef := by cases i; exact py; exact px
  have m : TrialMax A M := by
    intro n f hf
    obtain ⟨⟨Z,hz⟩,e⟩ := a.2 n f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact ⟨true,e⟩
    exact ⟨false,e⟩
  obtain ⟨μ,l⟩ := (exact_log_dominance continuous_of_discreteTopology pa).mp m
  have s := reg_bool_sum μ
  refine ⟨(μ : Measure Bool).real {false},⟨measureReal_nonneg,?_⟩,?_⟩
  · linarith [show 0 ≤ (μ : Measure Bool).real {true} from measureReal_nonneg]
  intro n f hf
  have fx := hf.nonneg px
  have fy := hf.nonneg py
  rcases le_or_gt (f M) 0 with hm|hm
  · exact hm.trans (mul_nonneg (Real.rpow_nonneg fx _) (Real.rpow_nonneg fy _))
  have v : (fun i => f (A i) / f M) ∈ ratios A M := ⟨n, f, hf, hm, fun _ => rfl⟩
  have b := reg_bool_product μ (l _ v)
  change 1 ≤ (f X / f M) ^ (μ : Measure Bool).real {true} *
    (f Y / f M) ^ (μ : Measure Bool).real {false} at b
  rw [Real.div_rpow fx hm.le,Real.div_rpow fy hm.le, div_mul_div_comm,← Real.rpow_add hm,
    s,Real.rpow_one,one_le_div hm] at b
  rwa [show 1 - (μ : Measure Bool).real {false} = (μ : Measure Bool).real {true} by linarith]

end QuantumSpectral

#print axioms QuantumSpectral.reg_bool_integral
#print axioms QuantumSpectral.reg_bool_sum
#print axioms QuantumSpectral.reg_bool_product
#print axioms QuantumSpectral.reg_weight
