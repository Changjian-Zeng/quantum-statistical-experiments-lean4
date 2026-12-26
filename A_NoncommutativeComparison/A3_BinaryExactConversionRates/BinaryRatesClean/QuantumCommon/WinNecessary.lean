import QuantumCommon.WinFilter
import QuantumCommon.WinMixPure
import QuantumCommon.WinResolution
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {U V W : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  {A : Sq U} {J : Matrix U Unit ℂ} {B : Sq V} {L : Matrix V Unit ℂ}
  [Fintype W] [DecidableEq W] {D S : Sq W}


theorem winSome {ι : Type} [Fintype ι] {f : ι → ℝ} (h : 0 < ∑ i, f i) :
    ∃ i, 0 < f i := by
  by_contra! hn
  exact h.not_ge (Finset.sum_nonpos (fun i _ => hn i))

theorem winWeight {P Q : Sq W} (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    0 ≤ (P*Q).trace.re := (Complex.nonneg_iff.mp (positive_trace_product hp hq).1).1

theorem winMixed_necessary (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1) (hs : S.PosSemidef) (hd : D.PosSemidef)
    (ho : 0 < (S*D).trace.re)
    (h : Exact (fun i : Fin 2 => ![A,J*Jᴴ] i ⊗ₖ ![D,S] i)
      (fun i => ![B,L*Lᴴ] i ⊗ₖ ![D,S] i)) :
    ∃ m, m ≤ Fintype.card W ^ 2 ∧ WinTable A J B L m := by
  obtain ⟨α,E,hS⟩ := winResolution hs
  obtain ⟨β,H,hD⟩ := winResolution hd
  let a : W × W → ℝ := fun p => β p.2 / α p.1
  let w : W × W → ℝ := fun p => α p.1 * (H p.2 * E p.1).trace.re
  have hw (p) : 0 ≤ w p :=
    mul_nonneg (hS.nonneg _) (winWeight (hD.psd _) (hS.psd _))
  have hp : ∃ p, 0 < a p ∧ 0 < w p := by
    rw [winProj_trace hS hD] at ho
    obtain ⟨i,hi⟩ := winSome ho
    obtain ⟨j,hj⟩ := winSome hi
    have hg : 0 < w (i,j) * β j := hj
    have h1 : 0 < β j := pos_of_mul_pos_right hg (hw _)
    have h2 : 0 < w (i,j) := pos_of_mul_pos_left hg h1.le
    have h3 : 0 < α i := pos_of_mul_pos_left h2
      (winWeight (hD.psd _) (hS.psd _))
    exact ⟨(i,j),div_pos h1 h3,h2⟩
  rw [sq,← Fintype.card_prod]
  apply winFilter hj hl (fun p => div_nonneg (hD.nonneg p.2) (hS.nonneg p.1)) hw hp
  intro v hv
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact winMix_test ha hb hj hl hs hd hS hD h v hv

theorem winPure_necessary (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1) (hs : S.PosSemidef) (hd : D.PosSemidef)
    (ho : 0 < (S*D).trace.re) (hss : S*S = S)
    (h : Exact (fun i : Fin 2 => ![A,J*Jᴴ] i ⊗ₖ ![D,S] i)
      (fun i => ![B,L*Lᴴ] i ⊗ₖ ![D,S] i)) :
    ∃ m, m ≤ Fintype.card W ∧ WinTable A J B L m := by
  obtain ⟨α,E,hS⟩ := winResolution hs
  obtain ⟨β,H,hD⟩ := winResolution hd
  refine winFilter (w := fun j => (H j * S).trace.re) hj hl hD.nonneg
    (fun i => (winWeight (hD.psd _) hs)) ?_
    (winMix_pure ha hb hj hl hs hd hS hD hss h)
  rw [trace_mul_comm,winProj_expand hD, Matrix.sum_mul,trace_sum,Complex.re_sum] at ho
  obtain ⟨i,hi⟩ := winSome ho
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero] at hi
  exact ⟨i,pos_of_mul_pos_left hi (winWeight (hD.psd _) hs),
    pos_of_mul_pos_right hi (hD.nonneg i)⟩
end QuantumCommon
