import GramFixed

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius NNReal

variable {I H A : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A]

def rootWeight (w : A → ℝ) : Mat A := diagonal fun b => (√(w b) : ℂ)

theorem weighted_norm_sq {w : A → ℝ} (hw : ∀ a, 0 < w a) (X : Mat A) :
    ‖X * rootWeight w‖^2 = ∑ a, ∑ b, w b * ‖X a b‖^2 := by
  rw [frob_sq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [rootWeight,mul_diagonal,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hw b).le,mul_comm]

theorem split_weight_bound {w : A → ℝ} (hw : ∀ a, 0 < w a) (T : Mat A) :
    ‖splitPart w T * rootWeight w‖ ≤ ‖T * rootWeight w‖ := by
  have eq : splitPart w T * rootWeight w = splitPart w (T * rootWeight w) := by
    ext a b
    simp [rootWeight,splitPart,mul_diagonal,mul_assoc]
  rw [eq]
  exact splitPart_norm hw _

omit [Fintype A] [DecidableEq A] in
theorem split_pair {w : A → ℝ} (hw : ∀ a, 0 < w a) {U : Mat A} (hu : U.IsHermitian)
    (a b : A) :
    w b * ‖splitPart w U a b‖^2 + w a * ‖splitPart w U b a‖^2 =
      harmonic (w a) (w b) * ‖U a b‖^2 := by
  have ha := hw a
  have hb := hw b
  have h : ‖U b a‖ = ‖U a b‖ := by rw [← hu.apply b a,norm_star]
  simp only [splitPart,of_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,h,harmonic]
  rw [add_comm (w b),abs_of_pos (by positivity),abs_of_pos (by positivity)]
  field_simp

theorem weighted_identity {w : A → ℝ} (hw : ∀ a, 0 < w a) {G : Mat A}
    (hg : G.IsHermitian) :
    ‖splitPart w (G-1) * rootWeight w‖^2 = gramSum G w := by
  let k := fun a b => w b * ‖splitPart w (G-1) a b‖^2
  have eq (a b) : gramTerm G w a b = k a b + k b a :=
    (split_pair hw (hg.sub isHermitian_one) a b).symm
  rw [weighted_norm_sq hw]
  simp only [gramSum,Fintype.sum_prod_type,eq,Finset.sum_add_distrib]
  change (∑ a, ∑ b, k a b) = ((∑ a, ∑ b, k a b) + ∑ a, ∑ b, k b a) / 2
  rw [Finset.sum_comm (f := fun a b => k b a)]
  ring

theorem weighted_fixed {w : A → ℝ} (hw : ∀ a, 0 < w a) {U F : Mat A}
    (hf : F = splitPart w (U - Fᴴ * F)) (hb : ‖F‖ ≤ 2 * ‖U‖) :
    (1-2 * ‖U‖) * ‖F * rootWeight w‖ ≤ ‖splitPart w U * rootWeight w‖ := by
  have e : F * rootWeight w =
      splitPart w U * rootWeight w - splitPart w (Fᴴ * F) * rootWeight w := by
    rw [← Matrix.sub_mul,← splitPart_sub,← hf]
  have n : ‖splitPart w (Fᴴ * F) * rootWeight w‖ ≤ 2*‖U‖ * ‖F * rootWeight w‖ := by
    refine (split_weight_bound hw _).trans ?_
    rw [Matrix.mul_assoc]
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.frobenius_norm_conjTranspose]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have h : ‖F * rootWeight w‖ ≤ ‖splitPart w U * rootWeight w‖ +
      ‖splitPart w (Fᴴ * F) * rootWeight w‖ := by
    nth_rw 1 [e]
    exact norm_sub_le _ _
  linarith

theorem deviation_norm (G : Mat A) : deviation G = ‖G-1‖ := by
  rw [deviation,Fintype.sum_prod_type]
  change √(∑ a, ∑ b, ‖(G-1) a b‖^2) = _
  rw [← frob_sq,Real.sqrt_sq (norm_nonneg _)]

theorem gram_factor {w : A → ℝ} (hw : ∀ a, 0 < w a) {G : Mat A}
    (hg : G.IsHermitian) (hd : deviation G < 1/4) :
    ∃ F : Mat A, ‖F‖ ≤ 2*deviation G ∧ (1+F)ᴴ * (1+F) = G ∧ IsUnit (1+F) ∧
      (1-2*deviation G)^2 * ‖F * rootWeight w‖^2 ≤ gramSum G w ∧
      ‖F * rootWeight w‖^2 ≤ (1+16*deviation G) * gramSum G w := by
  rw [deviation_norm] at hd ⊢
  obtain ⟨F,hb,hf⟩ := gram_fixed hw (G-1) hd
  have e : F + Fᴴ = G-1-Fᴴ * F := by
    have hs := splitPart_recover hw ((hg.sub isHermitian_one).sub
      (posSemidef_conjTranspose_mul_self F).isHermitian)
    rw [← hf] at hs
    exact hs
  have hp : (1+F)ᴴ * (1+F) = G := by
    rw [conjTranspose_add,conjTranspose_one]
    calc
      _ = 1 + (F+Fᴴ) + Fᴴ * F := by noncomm_ring
      _ = G := by rw [e]; abel
  have hi : IsUnit (1+F) := by
    have h := (Units.oneSub (-F) (by rw [norm_neg]; linarith)).isUnit
    rwa [Units.val_oneSub,sub_neg_eq_add] at h
  have ht : (1-2*‖G-1‖)^2 * ‖F * rootWeight w‖^2 ≤ gramSum G w := by
    rw [← mul_pow,← weighted_identity hw hg]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _))
      (weighted_fixed hw hf hb) 2
  have hn : 0 ≤ gramSum G w := by rw [← weighted_identity hw hg]; positivity
  exact ⟨F,hb,hp,hi,ht,gram_upper hn (norm_nonneg _) hd.le ht⟩

end MultipleDecisions
