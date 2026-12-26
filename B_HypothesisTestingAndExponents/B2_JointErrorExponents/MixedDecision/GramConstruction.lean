import GramReadout

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius NNReal

variable {I H A : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A]

theorem factor_test [Nonempty I] (g : A → I) (V : Matrix H A ℂ)
    (hv : ∀ b, ((Vᴴ * V) b b).re = 1)
    {F : Mat A} (hf : (1+F)ᴴ * (1+F) = Vᴴ * V) (hi : IsUnit (1+F)) :
    ∃ M : Test I H, ∀ b, 1 - ((Vᴴ * M.op (g b) * V) b b).re ≤ ∑ a, ‖F a b‖^2 := by
  obtain ⟨W,hW,hv'⟩ := orthogonal_frame V hf hi
  obtain ⟨M,hM⟩ := frame_test g hW
  refine ⟨M,fun b => ?_⟩
  have hh : Vᴴ * M.op (g b) * V = (1+F)ᴴ * mask g (g b) * (1+F) := by
    rw [← hv',conjTranspose_mul,← hM]
    simp only [Matrix.mul_assoc]
  rw [hh]
  exact column_leftover g F b (by rw [hf]; exact hv b)

theorem povm_gram_upper [Nonempty I] (g : A → I) (V : Matrix H A ℂ)
    (hv : ∀ b, ((Vᴴ * V) b b).re = 1) {w : A → ℝ} (hw : ∀ a, 0 < w a)
    (hd : deviation (Vᴴ * V) < 1/4) :
    ∃ M : Test I H,
      (1-2*deviation (Vᴴ * V))^2 * columnLoss M V g w ≤ gramSum (Vᴴ * V) w ∧
      columnLoss M V g w ≤ (1+16*deviation (Vᴴ * V)) * gramSum (Vᴴ * V) w := by
  obtain ⟨F,_,hf,hi,hk,ht⟩ := gram_factor hw
    (posSemidef_conjTranspose_mul_self V).isHermitian hd
  obtain ⟨M,hM⟩ := factor_test g V hv hf hi
  have he : columnLoss M V g w ≤ ‖F * rootWeight w‖^2 := by
    rw [weighted_norm_sq hw,Finset.sum_comm (f := fun a b => w b * ‖F a b‖^2)]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hM b) (hw b).le
  exact ⟨M,(mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans hk,he.trans ht⟩

theorem individual_gram_upper [Nonempty A] (V : Matrix H A ℂ)
    (hv : ∀ b, ((Vᴴ * V) b b).re = 1) {w : A → ℝ} (hw : ∀ a, 0 < w a)
    (hd : deviation (Vᴴ * V) < 1/4) :
    ∃ M : Test A H, columnLoss M V id w ≤
      (1+16*deviation (Vᴴ * V)) * gramSum (Vᴴ * V) w := by
  obtain ⟨M,_,hM⟩ := povm_gram_upper id V hv hw hd
  exact ⟨M,hM⟩

theorem finite_gram [Nonempty I] {g : A → I} (V : Matrix H A ℂ)
    (hg : grouped (Vᴴ * V) g) {w : A → ℝ} (hw : ∀ a, 0 < w a)
    (hd : deviation (Vᴴ * V) < 1/4) :
    let T := gramSum (Vᴴ * V) w
    let d := deviation (Vᴴ * V)
    (∀ M : Test I H, (1-d)*T ≤ columnLoss M V g w) ∧
    (∃ M : Test I H, columnLoss M V g w ≤ (1+16*d)*T) ∧
    (1-d)*T ≤ (⨅ M : Test I H, columnLoss M V g w) ∧
    (⨅ M : Test I H, columnLoss M V g w) ≤ (1+16*d)*T := by
  have hv (b) : ((Vᴴ * V) b b).re = 1 := by rw [hg b b rfl]; simp
  have lo (M : Test I H) := (povm_gram_lower M V hg hw).2.2.1
  obtain ⟨N,_,hN⟩ := povm_gram_upper g V hv hw hd
  refine ⟨lo,⟨N,hN⟩,gram_infimum V hg hw,le_trans (ciInf_le ?_ N) hN⟩
  refine ⟨(1-deviation (Vᴴ * V)) * gramSum (Vᴴ * V) w,?_⟩
  rintro _ ⟨M,rfl⟩
  exact lo M

end MultipleDecisions
