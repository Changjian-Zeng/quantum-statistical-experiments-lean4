import QuantumCommon.BinBack
import QuantumCommon.BinPaddingBound

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 2100000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K N : ℕ} {c : ℝ}

variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

theorem binWindow_match {A : Sq H} {R : Sq D} {V : Matrix D H ℂ}
    (ha : A.PosDef) (hr : R.PosDef) (ht : A.trace = 1) (hv : Vᴴ * V = 1)
    (h : R * V = (4:ℂ) • (V * A)) {t : ℝ} (hp : 0 < t)
    (hs : (R - (t:ℂ) • 1).PosSemidef) (k : ℕ) (hk : 4 / t ≤ 2^k) :
    BinScreen A R 1 V (k+1) := by
  obtain ⟨b,hb⟩ := binGrid (1/4) (by norm_num)
  let f (x : ℝ) := min (b x) k
  refine ⟨ha,hr,fun i => f (4 * ha.1.eigenvalues i) + 1,
    fun i => f (hr.1.eigenvalues i),1/4,by norm_num,fun i =>
      Nat.succ_le_succ (min_le_right ..),
    fun i => (min_le_right ..).trans (Nat.le_succ _),?_,?_,?_⟩
  · intro i
    have hu := binPadding_eigen_upper ha ht i
    have hd := ha.eigenvalues_pos i
    have hw : (1:ℝ)/4 ≤ (4 * ha.1.eigenvalues i)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by positivity)]
      norm_num
      linarith
    have h' := (hb _).2 hw
    have hpow : (2:ℝ)^f (4*ha.1.eigenvalues i) ≤ 2^b (4*ha.1.eigenvalues i) :=
      pow_le_pow_right₀ (by norm_num) (min_le_left ..)
    rw [pow_succ', mul_assoc]
    calc
      _ ≤ 2 * (2 * (4 * ha.1.eigenvalues i)⁻¹) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hpow (by norm_num : (0:ℝ) ≤ 1/4)).trans h') (by norm_num)
      _ = _ := by field_simp; norm_num
  · intro i
    change (hr.1.eigenvalues i)⁻¹ ≤ (2:ℝ)^(min (b (hr.1.eigenvalues i)) k) * (1/4)
    rcases le_total (b (hr.1.eigenvalues i)) k with h₁|h₁
    · rw [min_eq_left h₁]
      exact (hb _).1
    rw [min_eq_right h₁]
    have hh := binPadding_eigen_lower hr.1 hs i
    have h' := inv_anti₀ hp hh
    rw [div_eq_mul_inv] at hk
    linarith only [hk,h']
  · rw [Matrix.mul_one]
    refine binMatch_interval _ _ _ _ f ?_ ?_ (binMatch_basis ha.1 hr.1 h)
    · rw [conjTranspose_conjTranspose]
      exact Unitary.coe_mul_star_self _
    · have g : (hr.1.eigenvectorUnitary : Sq D) * (hr.1.eigenvectorUnitary : Sq D)ᴴ = 1 :=
        Unitary.coe_mul_star_self _
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc _ _ V, g, Matrix.one_mul, hv]

theorem binWindow_direct {A : Fin 2 → Sq H} {B : Fin 2 → Sq D}
    (ha : (A 0).PosDef) (hb : (B 0).PosDef) (ht : (A 0).trace = 1)
    (h : Exact A B) {t : ℝ} (hp : 0 < t)
    (hs : (A 0 - (t:ℂ) • 1).PosSemidef)
    (ht' : (B 0 - ((t * Fintype.card (H × D) : ℝ):ℂ) • 1).PosSemidef)
    (k : ℕ) (hk : 4 / t ≤ 2^k) : BinDirect A B (k+1) 5 := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨V,hV,R,he,hr,hm,hd,hl⟩ := binPadding_bound ha hb T (hT 0) hp hs ht'
  exact ⟨V,hV,R,(he _).trans (hT 1),hd,binWindow_match ha hr ht hV hm hp hl k hk⟩

end QuantumCommon
