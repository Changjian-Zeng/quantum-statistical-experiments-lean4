import PairEstimates

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A : Type} [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A]

def mask (g : A → I) (i : I) : Mat A := diagonal fun a => if g a = i then 1 else 0

omit [Fintype A] in
theorem mask_self (g : A → I) (i : I) : (mask g i)ᴴ = mask g i := by
  ext a b
  by_cases h : a = b
  · subst b
    by_cases e : g a = i <;> simp [mask,e]
  simp [mask,h,Ne.symm h]

def grouped (G : Mat A) (g : A → I) :=
  ∀ a b, g a = g b → G a b = if a = b then 1 else 0

theorem mask_compress {G : Mat A} {g : A → I} (hg : grouped G g) (i : I) :
    mask g i * G * mask g i = mask g i := by
  ext a b
  by_cases h : g a = i <;> by_cases k : g b = i
  · simp [mask,mul_diagonal,diagonal_mul,h,k,hg a b (h.trans k.symm),diagonal_apply]
  · have ne : a ≠ b := fun e => k (e ▸ h)
    simp [mask,mul_diagonal,diagonal_mul,h,k,ne]
  · simp [mask,mul_diagonal,diagonal_mul,h,diagonal_apply]
  · simp [mask,mul_diagonal,diagonal_mul,h,diagonal_apply]

theorem grouped_psd {G R : Mat A} {g : A → I} (hg : grouped G g) (i : I)
    (hr : R.PosSemidef) (hs : (G-R).PosSemidef) :
    (R - R * mask g i * R).PosSemidef := by
  have h := (hr.conjTranspose_mul_mul_same (1-mask g i * R)).add
      (hs.conjTranspose_mul_mul_same (mask g i * R))
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,mask_self,hr.isHermitian.eq] at h
  convert h using 1
  calc
    _ = R - R * mask g i * R - R * mask g i * R + R * (mask g i * G * mask g i) * R := by
      rw [mask_compress hg i]; abel
    _ = _ := by noncomm_ring

theorem grouped_bessel {G R : Mat A} {g : A → I} (hg : grouped G g) (i : I)
    (hr : R.PosSemidef) (hs : (G-R).PosSemidef) (b : A) :
    ∑ a, (if g a = i then ‖R a b‖^2 else 0) ≤ (R b b).re := by
  have h := (Complex.nonneg_iff.mp ((grouped_psd hg i hr hs).diag_nonneg (i := b))).1
  rw [Matrix.sub_apply,Complex.sub_re,sub_nonneg,Matrix.mul_apply,Complex.re_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro a _
  rw [mask,Matrix.mul_diagonal]
  by_cases e : g a = i
  · rw [ite_eq_left e,ite_eq_left e,mul_one,← hr.isHermitian.apply b a,mul_comm,Complex.star_def,
        Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  · simp [e]

omit [DecidableEq A] in
theorem gram_diag (B : Mat A) (a : A) :
    ((Bᴴ * B) a a).re = ∑ k, ‖B k a‖ ^ 2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [conjTranspose_apply,mul_comm,Complex.star_def,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem gram_cauchy {R : Mat A} (hr : R.PosSemidef) (a b : A) :
    ‖R a b‖ ≤ √(R a a).re * √(R b b).re := by
  let B := CFC.sqrt R
  have hb : Bᴴ = B := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian.eq
  have h : Bᴴ * B = R := by rw [hb]; exact CFC.sqrt_mul_sqrt_self _ hr.nonneg
  rw [← h,gram_diag,gram_diag,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul,conjTranspose_apply,norm_star] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => ‖B k a‖) (fun k => ‖B k b‖)

end MultipleDecisions
