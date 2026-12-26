import QuantumCommon.PulseReturnInner

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℕ}

theorem pulse_inner_square (V W : Fin r → Matrix κ ι ℂ) :
    ∑ i, ∑ j, ∑ k, Complex.normSq (W i j k - V i j k) =
      (pulseInner V V).re + (pulseInner W W).re - 2*(pulseInner V W).re := by
  simp only [pulseInner,Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem pulse_inner_le (V W : Fin r → Matrix κ ι ℂ)
    (hv : (pulseInner V V).re = 1) (hw : (pulseInner W W).re ≤ 1) :
    (pulseInner V W).re ≤ 1 := by
  have h := pulse_inner_square V W
  have h' : 0 ≤ ∑ i, ∑ j, ∑ k, Complex.normSq (W i j k - V i j k) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  linarith

theorem pulse_inner_eq (V W : Fin r → Matrix κ ι ℂ)
    (hv : (pulseInner V V).re = 1) (hw : (pulseInner W W).re ≤ 1)
    (he : (pulseInner V W).re = 1) : W = V := by
  have h := pulse_inner_square V W
  have h' : 0 ≤ ∑ i, ∑ j, ∑ k, Complex.normSq (W i j k - V i j k) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  have hz : ∑ i, ∑ j, ∑ k, Complex.normSq (W i j k - V i j k) = 0 := by linarith
  funext i
  ext j k : 1
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      Complex.normSq_nonneg (W i j k - V i j k))).mp hz i (Finset.mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Finset.sum_nonneg fun k _ =>
      Complex.normSq_nonneg (W i j k - V i j k))).mp hi j (Finset.mem_univ _)
  have hk := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Complex.normSq_nonneg (W i j k - V i j k))).mp hj k (Finset.mem_univ _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hk)

end QuantumCommon
