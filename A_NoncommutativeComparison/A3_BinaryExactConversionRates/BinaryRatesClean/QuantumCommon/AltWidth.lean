import QuantumCommon.AltOpt
import QuantumCommon.AltHellyScalePower

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


open Real

theorem altWidth (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ l n m : ℕ, n ≤ l → m ≤ l →
      ∀ (u : WinFace (fun i => tensorPowerMat (X i) n))
        (v : WinFace (fun i => tensorPowerMat (Y i) m)),
        ∃ W : ℝ, 0 ≤ W ∧ W ≤ L*l ∧
          ∀ c : ℝ, 1 ≤ c → c ≤ altOpt u v → WinFits u v c W := by
  obtain ⟨A,B,h⟩ := winPoly_width hx hy
  obtain ⟨D,hD⟩ := altScale_power_le hx (hy 0).1
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨((A+B+D:ℕ):ℝ) * log 2,by positivity,?_⟩
  intro l n m hn hm u v
  refine ⟨((max (A*n) (B*m) + D*m:ℕ):ℝ) * log 2,by positivity,?_,?_⟩
  · have h₁ := Nat.mul_le_mul_left A hn
    have h₂ := Nat.mul_le_mul_left B hm
    have h₃ := Nat.mul_le_mul_left D hm
    have hh : max (A*n) (B*m) + D*m ≤ (A+B+D)*l := by rw [add_mul,add_mul]; omega
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hlog.le
  · intro d hd he
    have ho := (altOpt_spec (fun i => tensorPowerMat_isQuantumState (hx i) n)
      (fun i => tensorPowerMat_isQuantumState (hy i) m) u v).2.1
    exact h n m u v d (D*m) hd (he.trans (ho.trans (hD _ _ u v)))

theorem altResolution {L : ℝ} (hl : 0 ≤ L) :
    ∃ M : ℕ, ∀ l k : ℕ, 0 < k → ∃ N : ℕ,
      2 ≤ N ∧ (winNetNat N).card ≤ M*(l+1)^2*k ∧
      ∀ W : ℝ, 0 ≤ W → W ≤ L*l → WinSize W (exp (1/(2*(k:ℝ)))) N := by
  obtain ⟨M,hM⟩ := winPolyCard_uniform hl (le_refl (0:ℝ)) zero_le_one
    (by norm_num : (0:ℝ) < 1/2)
  refine ⟨M,fun l k hk => ?_⟩
  obtain ⟨N,hN,h⟩ := hM l k hk
  have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht := h (exp (1/(2*(k:ℝ)))) (by rw [log_exp]; exact (div_le_iff₀ (by positivity)).mpr (by linarith))
    (by rw [log_exp]; field_simp; norm_num)
  rw [add_zero] at ht
  exact ⟨N,(ht 0 le_rfl (by positivity)).2.1,hN,ht⟩

end QuantumCommon
