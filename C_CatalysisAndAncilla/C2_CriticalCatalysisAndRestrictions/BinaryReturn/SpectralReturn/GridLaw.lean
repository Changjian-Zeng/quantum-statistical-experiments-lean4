import SpectralReturn.Law

noncomputable section
namespace SpectralReturn
open LatticeReturn Real
set_option maxHeartbeats 1200000

def grid (C D : Step) (M j : ℕ) (h : M=1 ∨ j=1) : Step where
  I := C.I × D.I
  p i := C.p i.1 * D.p i.2
  l i := (M:ℤ) * C.l i.1 + (j:ℤ) * D.l i.2
  pos i := mul_pos (C.pos _) (D.pos _)
  total := by simp only [Fintype.sum_prod_type, ← Finset.mul_sum, D.total,mul_one,C.total]
  zero := by
    obtain ⟨i,hi⟩ := C.zero
    obtain ⟨k,hk⟩ := D.zero
    exact ⟨(i,k), by simp [hi,hk]⟩
  one := by
    rcases h with e|e
    · obtain ⟨i,hi⟩ := C.one
      obtain ⟨k,hk⟩ := D.zero
      exact ⟨(i,k),by simp [hi,hk,e]⟩
    obtain ⟨i,hi⟩ := C.zero
    obtain ⟨k,hk⟩ := D.one
    exact ⟨(i,k),by simp [hi,hk,e]⟩
  symm := C.symm.prodCongr D.symm
  symm_l i := by simp [C.symm_l,D.symm_l, add_comm]
  symm_p i := by simp [C.symm_p,D.symm_p]

theorem Chart.join {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {a b : Spec I} {c d : Spec O} {C D : Step} {q A B : ℝ}
    (M j : ℕ) (h : M=1 ∨ j=1) (hc : Chart a b C (q*M) A) (hd : Chart c d D (q*j) B) :
    Chart (a.join c) (b.join d) (grid C D M j h) q (A+B) := by
  intro f
  rw [eval_join,hd]
  unfold Chart at hc
  change _ = exp (-(A+B)) * ∑ i : C.I × D.I, C.p i.1 * D.p i.2 *
    f (q * (((M:ℤ) * C.l i.1 + (j:ℤ) * D.l i.2:ℤ):ℝ))
  simp only [hc,Fintype.sum_prod_type,Finset.mul_sum,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,mul_add,← mul_assoc,neg_add,exp_add]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem grid_var (C D : Step) (M j : ℕ) (h : M=1 ∨ j=1) :
    (grid C D M j h).variance 0 = (M:ℝ)^2*C.variance 0+(j:ℝ)^2*D.variance 0 := by
  have m : ∑ k, D.p k * (D.l k:ℝ) = 0 := by
    simpa only [Step.mu,Step.prob_zero] using D.mu_zero
  have term (i : C.I) (k : D.I) :
      C.p i * D.p k * ((M:ℝ) * (C.l i:ℝ) + (j:ℝ) * (D.l k:ℝ))^2 =
        ((M:ℝ)^2*(C.p i*(C.l i:ℝ)^2)) * D.p k +
        (2 * M * j * (C.l i:ℝ) * C.p i) * (D.p k * (D.l k:ℝ)) +
        ((j:ℝ)^2*C.p i) * (D.p k * (D.l k:ℝ)^2) := by ring
  simp only [Step.variance,Step.prob_zero,Step.mu_zero,sub_zero]
  change (∑ i : C.I × D.I, C.p i.1 * D.p i.2 *
    (((M:ℤ) * C.l i.1 + (j:ℤ) * D.l i.2:ℤ):ℝ)^2) = _
  simp only [Fintype.sum_prod_type,Int.cast_add,Int.cast_mul,Int.cast_natCast,term,
    Finset.sum_add_distrib,← Finset.mul_sum,D.total,m,mul_zero,mul_one,Finset.sum_const_zero,add_zero,
    ← Finset.sum_mul,C.total]

end SpectralReturn
