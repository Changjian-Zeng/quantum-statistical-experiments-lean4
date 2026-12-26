import QuantumCommon.Weight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Positive sine weights and the common splitting fractions on a path
of D vertices. The virtual endpoints of the path have weight zero. -/
namespace QuantumCommon
open Real
set_option maxHeartbeats 1100000

theorem short_sine_path {D : ℕ} (hd : 2 ≤ D) :
    let c := cos (π/((D:ℝ)+1))
    4/5*c ∈ Set.Ioo (0:ℝ) 1 ∧
    ∃ w t : Fin D → ℝ, (∀ i, 0 < w i) ∧ (∀ i, t i ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ i, i.val = 0 → t i = 0) ∧ (∀ i, i.val+1 = D → t i = 1) ∧
      ∀ i j : Fin D, i.val+1 = j.val →
        2*c*w j*t j = w i ∧ 2*c*w i*(1-t i) = w j := by
  let θ := π/((D:ℝ)+1)
  change 4/5*cos θ ∈ Set.Ioo (0:ℝ) 1 ∧ _
  have hd' : (2:ℝ) ≤ (D:ℝ) := by exact_mod_cast hd
  have hθ : 0 < θ := by unfold θ; positivity
  have eθ : ((D:ℝ)+1)*θ = π := mul_div_cancel₀ _ (by positivity)
  have h₁ : θ < π/2 := by nlinarith
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h₁⟩
  let f (k : ℕ) := sin ((k:ℝ)*θ)
  have hf (k : ℕ) (h : k ≤ D+1) : 0 ≤ f k := by
    apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have h' : (k:ℝ) ≤ (D:ℝ)+1 := by exact_mod_cast h
    exact (mul_le_mul_of_nonneg_right h' hθ.le).trans_eq eθ
  let w := fun i : Fin D => f (i.val+1)
  have hw (i : Fin D) : 0 < w i := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    have h' : ((i.val+1:ℕ):ℝ) < (D:ℝ)+1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
    exact (mul_lt_mul_of_pos_right h' hθ).trans_eq eθ
  have hre (i : Fin D) : 2*cos θ*w i = f i.val + f (i.val+2) := by
    have h : (i.val:ℝ)*θ = ((i.val+1:ℕ):ℝ)*θ - θ := by push_cast; ring
    have h' : ((i.val+2:ℕ):ℝ)*θ = ((i.val+1:ℕ):ℝ)*θ + θ := by push_cast; ring
    unfold w f
    rw [h,h',sin_sub,sin_add]
    ring
  have hp (i : Fin D) : 0 < 2*cos θ*w i := mul_pos (by positivity) (hw i)
  let t (i : Fin D) := f i.val / (2*cos θ*w i)
  have ht (i : Fin D) : 2*cos θ*w i*t i = f i.val := mul_div_cancel₀ _ (hp i).ne'
  have htr (i : Fin D) : 2*cos θ*w i*(1-t i) = f (i.val+2) := by
    rw [mul_sub,mul_one,ht,hre,add_sub_cancel_left]
  refine ⟨⟨by positivity,by linarith [cos_le_one θ]⟩,w,t,hw,?_,?_,?_,?_⟩
  · intro i
    refine ⟨div_nonneg (hf _ (by omega)) (hp i).le,(div_le_one (hp i)).mpr ?_⟩
    rw [hre]
    exact le_add_of_nonneg_right (hf _ (by omega))
  · intro i hi
    simp [t,hi,f]
  · intro i hi
    have e : f (i.val+2) = 0 := by
      rw [show i.val+2 = D+1 by omega]
      unfold f
      push_cast
      rw [eθ,sin_pi]
    have he := htr i
    rw [e] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hp i).ne')).symm
  · intro i j hij
    rw [ht,htr]
    unfold w
    rw [← hij]
    exact ⟨rfl,rfl⟩

end QuantumCommon
