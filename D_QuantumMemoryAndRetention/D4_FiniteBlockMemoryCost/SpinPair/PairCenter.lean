import PairPrefix

noncomputable section
namespace SpinPair
open Module Finset GroupSampling GramPreparation SpinGrouped InnerProductSpace
open QuantumCommon GroupLocality Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 1900000
variable {E D I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [Fintype D] [Fintype I] {m M N : ℕ} {r t T μ p q c s z z' δ : ℝ}
  {A : D → Fin M → E} {B : D → Fin N → E} {X : Fin M → Fin N → ℂ}

def middle (T : ℝ) (X : Fin M → Fin N → ℂ) (i : Fin M) (j : Fin N) :=
  (mark T i:ℂ) * (mark T j:ℂ) * X i j

omit [FiniteDimensional ℂ E] in
theorem weaken {A : D → I → E} (h : SideBound A r) (le : r ≤ t) : SideBound A t := by
  intro x
  exact (h x).trans (mul_le_mul_of_nonneg_right le (sum_nonneg fun _ _ => sq_nonneg _))

theorem center {w : Fin M → ℝ} {f : Fin N → ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hu : c^2+s^2=1) (hz : 0 ≤ z) (hz'₀ : 0 ≤ z')
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ j, 0 ≤ f j)
    (hμ : 0 < μ) (ht : 0 ≤ t)
    (lim₁ : ∀ i : Fin M, (i.val:ℝ) < T → w i ≤ t * μ)
    (lim₂ : ∀ j : Fin N, (j.val:ℝ) < T → f j ≤ t * μ)
    (hm : (M:ℝ)*t ≤ z) (hn : (N:ℝ)*t ≤ z')
    (h : Carrier p q c s μ δ m) (hd : 0 < δ) (hr : 0 ≤ r) (gap : r ≤ 1-8*δ)
    (al : SideBound A r) (ar : SideBound B r)
    (cx : ∀ i j, ∑ d, ⟪A d i,B d j⟫_ℂ = X i j) :
    SpinGrouped.Realizes w f (middle T X) 2 (1-4*δ)
      (allocation p z (1 : Spin m)) (allocation q z' (spinTurn c s m)) := by
  let v := h.left
  let u := (h.z:ℂ)⁻¹ • h.right
  have hz' : 0 < h.z := by linarith [h.mass]
  have cr : ⟪v,u⟫_ℂ = 1 := by
    rw [show ⟪v,u⟫_ℂ = (h.z:ℂ)⁻¹ * ⟪h.left,h.right⟫_ℂ from inner_smul_right _ _ _,h.cross]
    exact inv_mul_cancel₀ (by exact_mod_cast hz'.ne')
  have l := lift_side (ray_bound v) (sq_nonneg _) (part_side T hr al)
    (t:=1-4*δ) (by unfold v; nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg h.left) h.normL 2) hr])
  have k : ‖u‖^2 * r ≤ 1-4*δ := by
    have e : ‖u‖ ≤ (h.z)⁻¹ := by
      rw [show ‖u‖ = ‖(h.z:ℂ)⁻¹ • h.right‖ from rfl,norm_smul,norm_inv,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hz']
      exact mul_le_of_le_one_right (by positivity) h.normR
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) e 2) hr)
    rw [inv_pow,inv_mul_le_iff₀ (by positivity)]
    have b : 1-2*δ ≤ h.z^2 := by nlinarith [h.mass]
    nlinarith [mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ 1-4*δ)]
  have g := lift_side (ray_bound u) (sq_nonneg _) (part_side T hr ar) k
  have both (x y : E) : ∑ j, ⟪rays E v j x,rays E u j y⟫_ℂ = ⟪x,y⟫_ℂ := by
    rw [ray_inner,cr,mul_one]
  refine ⟨_,inferInstance,_,_,l,g,lift_cross both ?_,ray_width _ _ _ _,
    ray_output hp hp' (by simp) hz hw hμ lim₁ ht hm h.left_mem (weaken l (by linarith)),
    ray_output hq hq' (spin_turn_unit m hu) hz'₀ hf hμ lim₂ ht hn
      (Submodule.smul_mem _ _ h.right_mem) (weaken g (by linarith))⟩
  intro i j
  simp only [part,middle,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    ← mul_sum,cx,mul_assoc]
  ring

end SpinPair
