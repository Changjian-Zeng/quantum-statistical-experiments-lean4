import SpectralReturn

noncomputable section
namespace DirectionalReturn
open Real Filter Topology LatticeReturn LatticeReturn.Family QuantumCommon AuxiliaryRadius
set_option maxHeartbeats 1100000

theorem positive_contact (k : ℕ) (hk : 1 ≤ k) :
    ∃ (B : ℕ) (a : ℝ) (hb : 1 < (B:ℝ)) (ha : 0 < a) (ha' : a < 1),
      let C := spread B a hb ha ha'
      Contact C base cost ∧ C.variance 0 = target k := by
  have ht : target k < 1/2 := by
    have ge : (1:ℝ) ≤ k := by exact_mod_cast hk
    have e := mul_pos cost_pos (show 0 < (k:ℝ) - 1/2 by linarith)
    exact div_lt_div_of_pos_right (exp_lt_one_iff.mpr (by linarith)) (by norm_num)
  obtain ⟨n,hn,hb,hw⟩ := wide_scale (target_pos k)
  let B := (2:ℕ)^n
  have be : (B:ℝ) = 2^n := by simp [B]
  obtain ⟨f,hf,mono,d,hd,der⟩ := cosh_ratio n hn
  rw [← be] at hb hw hf
  obtain ⟨a,ha,ha',var⟩ := choose_mix hw ht
  exact ⟨B,a,hb,ha,ha',contact_from_ratio hb ha ha' hf mono hd der (var.trans_lt ht),
    (spread_var hb ha ha').trans var⟩

theorem first_contact :
    ∃ (B : ℕ) (a : ℝ) (hb : 1 < (B:ℝ)) (ha : 0 < a) (ha' : a < 1),
      let C := spread B a hb ha ha'
      Contact C base cost ∧ C.variance 0 = target 1 :=
  positive_contact 1 le_rfl

theorem positive_plain {C D : Step} {J : ℝ} (h : Contact C D J) (hj : 0 < J) (k : ℕ)
    (level : log (√(D.variance 0 / C.variance 0)) = J*((k:ℝ)-1/2)) :
    ∀ᶠ n : ℕ in atTop, plainBlocks C.diagonal D.diagonal n (n-k) := by
  have hv := D.variance_pos 0
  have hu := C.variance_pos 0
  rw [log_sqrt (div_nonneg hv.le hu.le),log_div hv.ne' hu.ne'] at level
  apply SymmetricReturn.Plain.upper h k
  intro x
  simp only [sub_zero,neg_zero,mul_add]
  have lt : curve (C.variance 0) x < exp ((k:ℝ)*J) * curve (D.variance 0) x := by
    rw [curve,curve,← exp_add,exp_lt_exp]
    have l := div_le_div_of_nonneg_left (sq_nonneg x)
      (show 0 < 2*C.variance 0 by positivity)
      (mul_le_mul_of_nonneg_left h.spread.le (show (0:ℝ) ≤ 2 by norm_num))
    linarith
  exact add_lt_add lt lt

theorem first_plain {C D : Step} {J : ℝ} (h : Contact C D J) (hj : 0 < J)
    (level : log (√(D.variance 0 / C.variance 0)) = J*((1:ℝ)-1/2)) :
    ∀ᶠ n : ℕ in atTop, plainBlocks C.diagonal D.diagonal n (n-1) :=
  positive_plain h hj 1 (by simpa using level)

end DirectionalReturn
