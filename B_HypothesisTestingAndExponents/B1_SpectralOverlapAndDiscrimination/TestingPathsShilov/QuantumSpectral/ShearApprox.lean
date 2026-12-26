import QuantumSpectral.PolynomialGap
import QuantumSpectral.ValleeCut
import QuantumSpectral.ShearRows

namespace QuantumSpectral
open Polynomial Finset

theorem polynomial_separation {k : ℕ} (hk : 0 < k) (p : Fin k → Circle)
    (f : Polynomial ℂ) (hf : f.eval 0 = 1) (van : ∀ i, f.eval (p i : ℂ) = 0)
    (bound : ∀ z : ℂ, ‖z‖ = 1+1/(8*(k:ℝ)) → ‖f.eval z‖ ≤ 2) :
    ∃ q : ℕ → ℂ, q 0 = 1 ∧ (∀ i, ‖rowJet (64*k) 0 q (p i)‖ ≤ 1/4) ∧
      ∀ z : Circle, ‖∑ j ∈ range (64*k+1), q j * (z:ℂ)^j‖ ≤ 3 := by
  let R := 1+1/(8*(k:ℝ))
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hd : 0 < 32*k := by omega
  obtain ⟨q,low,_,b⟩ := vallee_three f.coeff f.natDegree (32*k) hd R (fun z hz => by
    rw [← eval_eq_sum_range]
    exact bound z hz)
  rw [show 2*(32*k) = 64*k by omega] at b
  let Q := partPoly (64*k) q
  have sm : ∀ z : ℂ, ‖z‖ = R → ‖Q.eval z‖ ≤ 3 :=
    fun z hz => by unfold Q; rw [part_eval]; exact b z hz
  have co : ∀ j < 32*k, q j = f.coeff j := by
    intro j hj
    rw [low j hj]
    split_ifs with e
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (lt_of_not_ge e)).symm
  refine ⟨q,?_,fun i => ?_,fun z => ?_⟩
  · rw [co _ hd,coeff_zero_eq_eval_zero,hf]
  · have est := disk_gap hk (Q-f) (fun z hz => by
      rw [eval_sub]
      exact (norm_sub_le _ _).trans
        ((add_le_add (sm z hz) (bound z hz)).trans (by norm_num))) (fun j hj => by
          rw [coeff_sub, sub_eq_zero]
          exact (part_coeff (64*k) q j (by omega)).trans (co j hj)) (p i)
    simp only [eval_sub,van,sub_zero,Q,part_eval] at est
    simpa only [rowJet,Nat.choose_zero_right,Nat.cast_one,mul_one,Nat.sub_zero] using est
  · rw [← part_eval]
    exact disk_cap Q (one_pos.trans_le hR) sm (by simpa using hR)

end QuantumSpectral