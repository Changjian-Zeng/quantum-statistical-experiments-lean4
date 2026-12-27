import DcReserveEffects

namespace DirectionalCalibration
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder

variable {I D T : Type} [Fintype I] [DecidableEq I] [Fintype D] [Nonempty D]

theorem reserve_large_effect (u v : I → ℂ) (n m : ℕ)
    (E : (Fin m → D) → Sq (Fin n → I)) (hs : ∑ w, E w = 1) :
    ∃ w, ‖star u ⬝ᵥ v‖ ^ n ≤ (Fintype.card D : ℝ) ^ m *
      ‖star (wordVec u n) ⬝ᵥ E w *ᵥ wordVec v n‖ := by
  let f w := star (wordVec u n) ⬝ᵥ E w *ᵥ wordVec v n
  obtain ⟨w,_,hw⟩ := exists_max_image univ (fun w => ‖f w‖) univ_nonempty
  refine ⟨w,?_⟩
  have h : ∑ z, f z = (star u ⬝ᵥ v) ^ n := by
    unfold f
    rw [← dotProduct_sum,← Matrix.sum_mulVec,hs,Matrix.one_mulVec,wordVec_dot]
  rw [← norm_pow, ← h]
  apply (norm_sum_le _ _).trans
  have hb := sum_le_card_nsmul _ _ _ hw
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] using hb

theorem reserve_scalar_bound {x c d y z : ℝ} {n m q : ℕ}
    (hx : 0 < x) (hc : 0 < c) (hd : 0 < d)
    (hn : n ≤ q*m) (h : x^n ≤ d^m * y) (h' : y^2 ≤ c^n * z) :
    (min 1 (x^2 / c) ^ q / d^2) ^ m ≤ z := by
  rw [div_pow,← pow_mul]
  have h1 : 0 ≤ min 1 (x^2/c) := by positivity
  apply (div_le_iff₀' (by positivity)).mpr
  refine (pow_le_pow_of_le_one h1 (min_le_left _ _) hn).trans ?_
  refine (pow_le_pow_left₀ h1 (min_le_right _ _) n).trans ?_
  rw [div_pow,pow_right_comm x,pow_right_comm d]
  apply (div_le_iff₀' (by positivity)).mpr
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)

theorem reserve_coordinate_floor (X : D → Sq I) (hx : ∀ d, IsQuantumState (X d))
    (u v : I → ℂ) (hne : star u ⬝ᵥ v ≠ 0)
    (hu : ∀ d, u ∈ LinearMap.range (X d).mulVecLin ∨ v ∈ LinearMap.range (X d).mulVecLin)
    (q : ℕ) :
    ∃ δ : D → ℝ, (∀ d, 0 < δ d) ∧ ∀ n m : ℕ, n ≤ q*m →
      ∀ (E : (Fin m → D) → Sq (Fin n → I)), (∀ w, (E w).PosSemidef) →
      ∑ w, E w = 1 → ∃ w, ∀ d, δ d ^ m ≤ ‖(E w * tensorPowerMat (X d) n).trace‖ := by
  choose C hC hp using fun d => reserve_overlap_control (X d) (hx d).1 u v (hu d)
  have hx' : 0 < ‖star u ⬝ᵥ v‖ := norm_pos_iff.mpr hne
  have hd : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun d => min 1 (‖star u ⬝ᵥ v‖ ^ 2 / C d) ^ q / (Fintype.card D : ℝ)^2,?_,?_⟩
  · intro d
    have := hC d
    positivity
  intro n m hnm E he hs
  obtain ⟨w,hw⟩ := reserve_large_effect u v n m E hs
  have hw' : E w ≤ 1 := (single_le_sum (fun j _ => (he j).nonneg) (mem_univ w)).trans hs.le
  exact ⟨w,fun d => reserve_scalar_bound hx' (hC d) hd hnm hw (hp d n (E w) (he w) hw')⟩

omit [Nonempty D] in
theorem reserve_word_product (Z : D → Sq D) (δ : D → ℝ) (hδ : ∀ d, 0 < δ d)
    {m : ℕ} (hm : 0 < m) (w : Fin m → D) (hw : ∀ d, δ d ^ m ≤ ‖tensorPowerMat (Z d) m w w‖) :
    ∃ a, ∏ d, δ d ≤ ∏ d, ‖Z d a a‖ := by
  classical
  obtain ⟨w₀⟩ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have h : (∏ d, δ d) ^ m ≤ ∏ d, ‖tensorPowerMat (Z d) m w w‖ := by
    rw [← prod_pow]
    exact prod_le_prod₀ (fun d _ => (pow_pos (hδ d) m).le) (fun d _ => hw d)
  simp only [tensorPowerMat_apply,norm_prod] at h
  rw [prod_comm] at h
  let f (a : D) := ∏ d, ‖Z d a a‖
  obtain ⟨a,_,ha⟩ := exists_max_image univ f ⟨w w₀,mem_univ _⟩
  have ht : (∏ d, δ d) ^ m ≤ f a ^ m := calc
    _ ≤ ∏ j, f (w j) := h
    _ ≤ ∏ _ : Fin m, f a := prod_le_prod₀
      (fun _ _ => prod_nonneg fun _ _ => norm_nonneg _) (fun j _ => ha _ (mem_univ (w j)))
    _ = f a ^ m := by simp
  refine ⟨a,le_of_not_gt fun hlt => ?_⟩
  exact (pow_lt_pow_left₀ hlt (prod_nonneg fun _ _ => norm_nonneg _) hm.ne').not_ge ht

end DirectionalCalibration
