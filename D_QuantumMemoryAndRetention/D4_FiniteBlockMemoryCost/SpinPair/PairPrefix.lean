import PairFrames
noncomputable section
namespace SpinPair

open Module Finset GroupSampling GramPreparation SpinGrouped InnerProductSpace
open QuantumCommon GroupLocality Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 1500000
variable {E F D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
   [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
   [Fintype D] {m n M N : ℕ} {r t T μ p z : ℝ} {A : D → Fin M → E}

def mark (T : ℝ) {M : ℕ} (i : Fin M) : ℝ := if (i.val:ℝ) < T then 1 else 0

def part (T : ℝ) (A : D → Fin M → E) (d : D) (i : Fin M) := (mark T i:ℂ) • A d i

omit [FiniteDimensional ℂ E] in
theorem part_side (T : ℝ) (hr : 0 ≤ r) (a : SideBound A r) : SideBound (part T A) r := by
  intro x
  simp only [part,smul_smul]
  apply (a (fun i => x i * (mark T i:ℂ))).trans
  apply mul_le_mul_of_nonneg_left _ hr
  apply sum_le_sum
  intro i _
  unfold mark
  split <;> simp

def rays (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (v : F) (j : Fin (finrank ℂ E)) : E →L[ℂ] F := rankOne ℂ v (stdOrthonormalBasis ℂ E j)

omit [FiniteDimensional ℂ F] in
theorem ray_inner (v u : F) (x y : E) :
    ∑ j, ⟪rays E v j x,rays E u j y⟫_ℂ = ⟪x,y⟫_ℂ * ⟪v,u⟫_ℂ := by
  rw [← (stdOrthonormalBasis ℂ E).sum_inner_mul_inner x y,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [rays,rays,rankOne_apply,rankOne_apply,inner_smul_left,inner_smul_right,inner_conj_symm,mul_assoc]

omit [FiniteDimensional ℂ F] in
theorem ray_bound (v : F) (x : E) : ∑ k, ‖rays E v k x‖^2 ≤ ‖v‖^2 * ‖x‖^2 := by
  apply le_of_eq
  apply Complex.ofReal_injective
  rw [mul_comm,Complex.ofReal_mul,Complex.ofReal_sum]
  simp only [Complex.ofReal_pow]
  have h := ray_inner v v x x
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact h

omit [Fintype D] in
theorem ray_width (v u : F) (A : D → Fin M → E) (B : D → Fin N → E)
    (a : D × Fin (finrank ℂ E)) :
    imageWidth (lift (rays E v) A a) (lift (rays E u) B a) ≤ 2 := by
  let f : Bool → F := fun t => if t then v else u
  apply le_trans (b := finrank ℂ (Submodule.span ℂ (Set.range f))) _ ((finrank_range_le_card f).trans (by simp))
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro x (⟨i,rfl⟩|⟨j,rfl⟩)
  · rw [lift,rays,rankOne_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨true,rfl⟩)
  rw [lift,rays,rankOne_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨false,rfl⟩)

theorem ray_output {S : Spin m} {w : Fin M → ℝ} {v : Space (spinSpace m)}
    (hp : 0 < p) (hp' : p < 1/2) (hS : Sᴴ*S=1) (hz : 0 ≤ z)
    (hw : ∀ i, 0 ≤ w i) (hμ : 0 < μ)
    (lim : ∀ i : Fin M, (i.val:ℝ) < T → w i ≤ t * μ) (ht : 0 ≤ t)
    (hm : (M:ℝ)*t ≤ z) (hv : v ∈ region p μ S)
    (h : SideBound (lift (rays E v) (part T A)) 1) :
    columnOutput (lift (rays E v) (part T A)) w ≤ allocation p z S := by
  let P := (region p μ S).starProjection
  let B := lift (rays E v) (part T A)
  have m (i : Fin M) : (∑ d, rankOne ℂ (B d i) (B d i)) ≤ P := by
    refine column_band_order (fun d => ?_) (column_energy h i)
    unfold B
    rw [lift,rays,rankOne_apply]
    exact Submodule.smul_mem _ _ hv
  have u : 0 ≤ P := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive,ContinuousLinearMap.isPositive_iff_complex]
    intro x
    unfold P
    rw [column_projection_inner]
    exact ⟨rfl,sq_nonneg _⟩
  have step (i : Fin M) : (w i:ℂ) • (∑ d, rankOne ℂ (B d i) (B d i)) ≤
      (t:ℂ) • ((μ:ℂ) • P) := by
    rw [smul_smul,← Complex.ofReal_mul]
    by_cases f : (i.val:ℝ) < T
    · exact (smul_le_smul_of_nonneg_left (m i) (Complex.zero_le_real.mpr (hw i))).trans
        (smul_le_smul_of_nonneg_right (Complex.real_le_real.mpr (lim i f)) u)
    simpa only [B,lift,part,mark,ite_eq_right f,Complex.ofReal_zero,zero_smul,map_zero,
      Finset.sum_const_zero,smul_zero] using (show 0 ≤ ((t*μ:ℝ):ℂ) • P from
        smul_nonneg (Complex.zero_le_real.mpr (mul_nonneg ht hμ.le)) u)
  apply le_trans (sum_le_sum fun i _ => step i)
  rw [sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul,← Complex.ofReal_natCast,← Complex.ofReal_mul]
  exact (smul_le_smul_of_nonneg_right (Complex.real_le_real.mpr hm)
    (smul_nonneg (Complex.zero_le_real.mpr hμ.le) u)).trans
    (smul_le_smul_of_nonneg_left (region_order hp hp' hS) (Complex.zero_le_real.mpr hz))

end SpinPair
