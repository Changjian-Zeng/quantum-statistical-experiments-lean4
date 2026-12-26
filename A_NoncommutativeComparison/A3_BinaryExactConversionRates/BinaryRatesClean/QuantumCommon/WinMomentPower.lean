import QuantumCommon.WinMomentBound

/-! A single choice of exponents controls every pair of tensor powers. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1300000

variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {A : Sq U} {B : Sq V}

theorem winMoment_power_spectrum (ha : A.PosDef) (ht : A.trace = 1) :
    ∃ L : ℕ, ∀ n : ℕ, ∀ i : Fin n → U,
      let x := (tensorPowerMat_posDef ha n).1.eigenvalues i
      (0 < x ∧ x ≤ 1) ∧ x⁻¹ ≤ ((2:ℝ)^L)^n := by
  obtain ⟨a,hp,hs⟩ := mean_psd_scale ha PosSemidef.one
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt a⁻¹ (show (1:ℝ) < 2 by norm_num)
  refine ⟨L,fun n i => ?_⟩
  have h := tensorPowerMat_posDef ha n
  have he := binPower_floor ha.posSemidef hp.le hs n
  have hl := binPadding_eigen_lower h.1 he i
  have hu : (tensorPowerMat A n).trace = 1 := by rw [tensorPowerMat_trace, ht, one_pow]
  refine ⟨⟨h.eigenvalues_pos i, binPadding_eigen_upper h hu i⟩, ?_⟩
  have hi := one_div_le_one_div_of_le (pow_pos hp n) hl
  rw [one_div, one_div, ← inv_pow] at hi
  exact hi.trans (pow_le_pow_left₀ (by positivity) hL.le n)

theorem winMoment_power (ha : A.PosDef) (hta : A.trace = 1) (hb : B.PosDef) (htb : B.trace = 1) :
    ∃ L M : ℕ, ∀ (n m : ℕ) (I : Type) [Fintype I] [DecidableEq I]
      (P : (Fin n → U) → Sq I) (Q : (Fin m → V) → Sq I) (c : ℝ),
      let x := (tensorPowerMat_posDef ha n).1.eigenvalues
      let y := (tensorPowerMat_posDef hb m).1.eigenvalues
      (∀ i, (P i).PosSemidef) → (∀ j, (Q j).PosSemidef) →
      (∑ i, P i = ∑ j, Q j) → 1 ≤ c → WinMoment P Q x y c →
      ∃ (p : ℕ) (a : (Fin n → U) → ℕ) (b : (Fin m → V) → ℕ),
        8*c ≤ 2^p ∧ (2:ℝ)^p < 16*c ∧
        (∀ i, a i ≤ p+max (L*n) (M*m)) ∧ (∀ j, b j ≤ p+max (L*n) (M*m)) ∧
        (∀ i, 2^a i * ((2:ℝ)^p)⁻¹ ≤ (x i)⁻¹) ∧
        (∀ j, ((2:ℝ)^p*y j)⁻¹ ≤ 2^b j * ((2:ℝ)^p)⁻¹) ∧ BinInterval P Q a b := by
  obtain ⟨L,hL⟩ := winMoment_power_spectrum ha hta
  obtain ⟨M,hM⟩ := winMoment_power_spectrum hb htb
  refine ⟨L,M,?_⟩
  intro n m I _ _ P Q c x y hp hq ht hc hm
  exact winMoment_bound _ hp hq ht (fun i => (hL n i).1) (fun j => (hM m j).1) hc hm
    (fun i => winMoment_block_le (hL n i).2 (le_max_left _ _))
    (fun j => winMoment_block_le (hM m j).2 (le_max_right _ _))

end QuantumCommon
