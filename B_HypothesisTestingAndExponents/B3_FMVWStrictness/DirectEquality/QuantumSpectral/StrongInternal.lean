import QuantumSpectral.StrongApproxWord
import QuantumSpectral.StrongSelection
import QuantumSpectral.StrongUniform
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

open Filter Topology

private theorem scaled_trace {d : ℕ} {A B : Space d}
    (ha : A.PosSemidef) (hb : B.PosSemidef) {c : ℂ} (hc : ‖c‖ ≤ 2) :
    ((c • A)*B).trace.re ≤ 2 * (A*B).trace.re := by
  have im : (A*B).trace.im = 0 := by
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
    rw [Matrix.star_eq_conjTranspose] at hC
    rw [hC, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simpa using (Complex.le_def.mp (hb.mul_mul_conjTranspose_same C).trace_nonneg).2.symm
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,im,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans hc) (trace_pair ha hb)

theorem internal_sample (ht : StateFamily T) (n : ℕ) :
    ∃ F : Set (Space m), TestSample T F n (2*(n+1)^(m^2)) ∧ F.ncard ≤ (n+1)^(m^2) := by
  obtain ⟨P,hP⟩ := word_approx_frame ht n
  obtain ⟨sub,ne,fin,hcard,_⟩ := ht.pick (wordSpan_pos ht n) P
  have bound := wordSpan_bound T n
  refine ⟨_,⟨sub,ne,fin,(hcard.trans bound).trans (by omega),?_⟩,hcard.trans bound⟩
  rintro f ⟨A,hA,e⟩ b hb h Y hy
  obtain ⟨c,hc,he⟩ := hP Y hy
  rw [e Y (ht.2 Y hy).1,expectation,he,trace_sum_mul]
  apply (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => 2*b) ?_).trans
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,mul_comm _ (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast bound) (by norm_num)) hb
  · intro i _
    have hz := (ht.2 _ (P i).property).1
    have hh := h _ ⟨i,rfl⟩
    rw [e _ hz] at hh
    exact (scaled_trace (tensor_positive hz n) hA (hc i)).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))

/-- Even a nonclosed family has genuine internal samples. They are chosen
before the null family and before the real threshold. -/
theorem internal_moving (ht : StateFamily T) :
    ∃ F : ℕ → Set (Space m),
      (∀ n, TestSample T (F n) n (2*(n+1)^(m^2)) ∧ (F n).ncard ≤ (n+1)^(m^2)) ∧
      ∀ S, StateFamily S → ∀ r : ℝ,
        Tendsto (fun n : ℕ => -Real.log (bestSuccess S (F n) n r) / n) atTop
          (𝓝 (strongRate S T r)) := by
  choose F hf using internal_sample ht
  exact ⟨F,hf,fun _ hs => sample_rate hs ht (by decide : 0 < 2) (fun n => (hf n).1)⟩

end QuantumSpectral
