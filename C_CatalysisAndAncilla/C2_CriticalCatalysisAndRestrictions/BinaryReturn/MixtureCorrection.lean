import MixtureChannel

noncomputable section
namespace FlagMixture
open Matrix QuantumFlags FlagSlopes FlagCompletion
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y E : Matrix I I ℂ} {T U V : Matrix O O ℂ} {d θ m : ℝ}

theorem weights (hθ : 0 < θ) (ht : θ < 1) (hd : 0 < d) (hd' : d < 1) :
    ∃ u η c : ℝ, 0 < u ∧ u ≤ 1-u ∧ 0 < η ∧ η < 1 ∧ 0 < c ∧
      d = η*(1-θ*u) ∧ 1-η = η*θ*c := by
  let u := (1-d)/2
  have h : 0 < u := by unfold u; linarith
  have v : d < 1 - θ*u := by
    have t := mul_lt_mul_of_pos_right ht h
    unfold u at *
    linarith
  have e := hd.trans v
  let η := d/(1-θ*u)
  have p : 0 < η := div_pos hd e
  have q : η < 1 := (div_lt_one e).mpr v
  refine ⟨u,η,(1-η)/(η*θ),h,by unfold u; linarith,p,q,
    div_pos (sub_pos.mpr q) (mul_pos p hθ),?_,?_⟩
  · exact (div_mul_cancel₀ _ e.ne').symm
  exact (mul_div_cancel₀ _ (mul_pos p hθ).ne').symm

omit [Fintype O] [DecidableEq O] in
theorem blend_identity {u η c : ℝ} (e : d = η*(1-θ*u)) (a : 1-η = η*θ*c)
    (T U V : Matrix O O ℂ) :
    blend η T (blend θ V (blend u V U + c • (U-T))) = blend d U V := by
  unfold blend
  rw [e]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul]
  have b : 1 - (η : ℂ) = (η : ℂ)*θ*c := by exact_mod_cast a
  push_cast
  linear_combination (T i j-U i j) * b

theorem corrected (ht : T.PosSemidef) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (t : T.trace = 1) (p : U.trace = 1) (q : V.trace = 1)
    (k : m • (1 : Matrix O O ℂ) ≤ U+V)
    {u c : ℝ} (u₀ : 0 < u) (u₁ : u ≤ 1-u) (c₀ : 0 < c)
    (b : (CFC.abs (T-U)).trace.re / 2 ≤ u*m/c) :
    (blend u V U + c • (U-T)).PosSemidef ∧ (blend u V U + c • (U-T)).trace = 1 := by
  constructor
  · have t' := (order_bounds hu ht (t.trans p.symm) b).2
    have a : T-U ≤ (u*m/c) • (1 : Matrix O O ℂ) := sub_le_comm.mp t'
    have f := smul_le_smul_of_nonneg_left a c₀.le
    rw [smul_smul,mul_div_cancel₀ _ c₀.ne',mul_smul] at f
    have r : u • (U+V) ≤ blend u V U := by
      rw [smul_add,blend,add_comm]
      exact add_le_add_left (smul_le_smul_of_nonneg_right u₁ hv.nonneg) _
    apply Matrix.nonneg_iff_posSemidef.mp
    rw [← neg_sub T U,smul_neg,← sub_eq_add_neg,sub_nonneg]
    exact f.trans ((smul_le_smul_of_nonneg_left k u₀.le).trans r)
  simp only [blend,trace_add,trace_smul,trace_sub,t,p,q,sub_self,smul_zero,add_zero,
    ← add_smul,sub_add_cancel,one_smul]

theorem path_interior (hx : X.PosSemidef) (e : Exclusive X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (hm : 0 < m) (k : m • (1 : Matrix O O ℂ) ≤ U+V)
    (h : FlagCriteria.Approximate (fun T => HasPureReturn X Y T V) U)
    (hd : 0 < d) (hd' : d < 1) : HasPureReturn X Y (blend d U V) V := by
  obtain ⟨θ,E,g⟩ := detect_exists hx e
  obtain ⟨u,η,c,a,b,p,q,r,i,j⟩ := weights g.pos g.small hd hd'
  obtain ⟨T,hT,tT,f,w⟩ := h (u*m/c) (div_pos (mul_pos a hm) r)
  obtain ⟨pos,tr⟩ := corrected hT hu hv tT tu tv k a b r f
  have z := blend_return w (prepare g tx ty pos hv tr tv) p.le q.le
  rwa [blend_identity i j] at z

end FlagMixture
