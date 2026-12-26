import QuantumCommon.GapShear

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {I E : Type} [Fintype I] [Fintype E] {w : I → ℝ} {v : I → E → ℂ}
  {a : I → ℂ} {i j : I} {δ : ℝ}

theorem gap_split
    (hw : ∀ r, 0 ≤ w r) (hs : ∑ r, w r = 1)
    (hv : ∀ r, ∑ t, ‖v r t‖ ^ 2 = 1) (ha : ∀ r, ‖a r‖ = 1)
    (hij : i ≠ j) (hd : 0 ≤ δ) (hi : δ ≤ w i) (hj : δ ≤ w j) :
    ∃ (x y : I ⊕ Bool → E → ℂ) (p : I ⊕ Bool → ℝ), (∀ r, 0 ≤ p r) ∧
      (∑ r, (w r : ℂ) • a r • vecProj (v r)) =
        ∑ r, (p r : ℂ) • vecMulVec (x r) (star (y r)) ∧
      (∑ r, p r * ∑ t, ‖x r t‖ ^ 2) = 1 - δ * (‖star (v i) ⬝ᵥ v j‖ ^ 2 * ‖a i - a j‖ ^ 2 / 4) ∧
      (∑ r, p r * ∑ t, ‖y r t‖ ^ 2) = 1 - δ * (‖star (v i) ⬝ᵥ v j‖ ^ 2 * ‖a i - a j‖ ^ 2 / 4) := by
  obtain ⟨x₁,x₂,y₁,y₂,hm,hx,hy⟩ := gap_shear (hv i) (hv j) (ha i) (ha j)
  let q (r : I) := w r - (if r = i then δ else 0) - (if r = j then δ else 0)
  have hq : ∑ r, q r = 1 - δ - δ := by
    simp [q, Finset.sum_sub_distrib, hs]
  let p : I ⊕ Bool → ℝ := Sum.elim q (fun _ => δ)
  let x : I ⊕ Bool → E → ℂ := Sum.elim (fun r => a r • v r) (fun b => if b then x₁ else x₂)
  let y : I ⊕ Bool → E → ℂ := Sum.elim v (fun b => if b then y₁ else y₂)
  have hm' (r) : vecMulVec (a r • v r) (star (v r)) = a r • vecProj (v r) := by
    ext t u
    simp [vecProj]
  have hq' : ∑ r, (q r : ℂ) • a r • vecProj (v r) =
      (∑ r, (w r : ℂ) • a r • vecProj (v r)) -
      (δ : ℂ) • a i • vecProj (v i) - (δ : ℂ) • a j • vecProj (v j) := by
    simp [q, Complex.ofReal_sub, sub_smul, ite_smul, Finset.sum_sub_distrib]
  have hua (r) : ∑ t, ‖(a r • v r) t‖ ^ 2 = 1 := by
    simp [ha, hv]
  refine ⟨x,y,p,?_,?_,?_,?_⟩
  · rintro (r|r)
    · change 0 ≤ q r
      by_cases h : r = i
      · simpa [q,h,hij] using sub_nonneg.mpr hi
      · by_cases g : r = j
        · simpa [q,g,Ne.symm hij] using sub_nonneg.mpr hj
        · simpa [q,g,h] using hw r
    · exact hd
  · rw [Fintype.sum_sum_type,Fintype.sum_bool]
    simp only [x,y,p,Sum.elim_inl,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false,hm',hq']
    rw [← smul_add,hm, smul_add]
    abel
  · rw [Fintype.sum_sum_type,Fintype.sum_bool]
    simp only [x,p,Sum.elim_inl,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false,hua,mul_one,hq]
    rw [← mul_add,hx]
    ring
  · rw [Fintype.sum_sum_type,Fintype.sum_bool]
    simp only [y,p,Sum.elim_inl,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false,hv,mul_one,hq]
    rw [← mul_add,hy]
    ring

end QuantumCommon
