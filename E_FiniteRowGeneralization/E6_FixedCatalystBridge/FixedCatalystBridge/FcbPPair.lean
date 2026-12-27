import FcbPGram

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure
open scoped Kronecker ComplexOrder MatrixOrder

variable {I D T E : Type}

theorem ray_scale {c : ℂ} {r : ℝ} (h : ‖c‖ ≤ r) :
    ∃ u v : Fin 2 → ℂ, star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧
      (r : ℂ) * (star u ⬝ᵥ v) = c := by
  let a := c / r
  have ha : ‖a‖ ≤ 1 := by
    rw [show a = c / r from rfl,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg ((norm_nonneg _).trans h)]
    exact div_le_one_of_le₀ h ((norm_nonneg _).trans h)
  have hb : (r : ℂ) * a = c := by
    by_cases hr : r = 0
    · rw [hr] at h
      simp [hr,norm_le_zero_iff.mp h]
    exact mul_div_cancel₀ c (Complex.ofReal_ne_zero.mpr hr)
  let b := Real.sqrt (1 - ‖a‖ ^ 2)
  have e : (b:ℂ) * b = 1 - (‖a‖:ℂ) ^ 2 := by
    exact_mod_cast (show b*b = 1 - ‖a‖ ^ 2 from Real.mul_self_sqrt
      (by nlinarith [norm_nonneg a]))
  refine ⟨![(1:ℂ),0],![a,(b:ℂ)],by simp [dotProduct,Fin.sum_univ_two],?_,?_⟩
  · simp only [dotProduct,Fin.sum_univ_two,Pi.star_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Complex.star_def,Complex.conj_ofReal,e]
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    ring
  simpa [dotProduct,Fin.sum_univ_two] using hb

theorem ray_scale_gram [Fintype D] (U V : Sq D) (u v : Fin 2 → ℂ) :
    (∑ a : D × Fin 2, star (u a.2 • U.col a.1) ⬝ᵥ (v a.2 • V.col a.1)) =
      (Uᴴ * V).trace * (star u ⬝ᵥ v) := by
  rw [Fintype.sum_prod_type]
  rw [trace,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show star u ⬝ᵥ v = ∑ i, star u i * v i from rfl,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (Uᴴ * V) k k = star (U.col k) ⬝ᵥ V.col k := rfl
  rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    Pi.star_apply,diag_apply,e]
  ring

theorem ray_scale_state [Fintype D] (U : Sq D) {u : Fin 2 → ℂ}
    (hu : star u ⬝ᵥ u = 1) :
    ∑ a : D × Fin 2, vecProj (u a.2 • U.col a.1) = U * Uᴴ := by
  ext i j : 1
  rw [Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.sum_apply,conjTranspose_apply]
  calc
    _ = (star u ⬝ᵥ u) * (U i k * star (U j k)) := by
      rw [dotProduct,Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [vecProj_apply,Pi.smul_apply,smul_eq_mul,col_apply,star_mul,Pi.star_apply]
      ring
    _ = _ := by rw [hu,one_mul]

theorem ray_binary [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
    {x y : I → ℂ} {A B : Sq D} (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B)
    (h : ‖star x ⬝ᵥ y‖ ≤ rootFidelity A B) :
    ∃ Φ : CPTPMap I D, Φ.apply (vecProj x) = A ∧ Φ.apply (vecProj y) = B := by
  obtain ⟨U,V,hu,hv,he⟩ := uhlmann_exists_optimal_purification ha.1 hb.1
  obtain ⟨u,v,h₀,h₁,hc⟩ := ray_scale h
  let z : Fin 2 → D × Fin 2 → D → ℂ :=
    ![fun a => u a.2 • U.col a.1,fun a => v a.2 • V.col a.1]
  have hg (i j : Fin 2) :
      ∑ e, star (z i e) ⬝ᵥ z j e = star (![x,y] i) ⬝ᵥ ![x,y] j := by
    have hxy : ∑ e, star (z 0 e) ⬝ᵥ z 1 e = star x ⬝ᵥ y := by
      rw [show ∑ e, star (z 0 e) ⬝ᵥ z 1 e = _ from ray_scale_gram U V u v,he,hc]
    fin_cases i <;> fin_cases j
    · exact (ray_scale_gram U U u u).trans (by rw [trace_mul_comm,hu,ha.2,h₀,one_mul]; exact hx.symm)
    · exact hxy
    · change ∑ e, star (z 1 e) ⬝ᵥ z 0 e = star y ⬝ᵥ x
      rw [star_dotProduct y x,← hxy,star_sum]
      exact Finset.sum_congr rfl (fun e _ => star_dotProduct _ _)
    exact (ray_scale_gram V V v v).trans (by rw [trace_mul_comm,hv,hb.2,h₁,one_mul]; exact hy.symm)
  have hs (i : Fin 2) : ∑ e, vecProj (z i e) = ![A,B] i := by
    fin_cases i
    · exact (ray_scale_state U h₀).trans hu
    exact (ray_scale_state V h₁).trans hv
  obtain ⟨Φ,e⟩ := ray_columns (x := ![x,y]) (Y := ![A,B]) z hg hs
  exact ⟨Φ,e 0,e 1⟩

end FixedCatalystBridge

