import JointDegree
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
namespace LieMemory
open Matrix NormedSpace JointOrdered JointTransport JointPowers
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I J E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 900000
theorem joint_trace_log_analytic [Nonempty I] {C : Matrix I I ℂ} (hC : C.IsHermitian)
    (L : E →L[ℝ] Matrix I I ℂ) (hL : ∀ x, (L x).IsHermitian) (x : E) :
    AnalyticAt ℝ (fun y => Real.log (exp C * exp (L y)).trace.re) x := by
  let T : Matrix I I ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun M := (exp C * M).trace.re
    map_add' := by intro A B; rw [Matrix.mul_add,trace_add,Complex.add_re]
    map_smul' := by
      intro a A
      rw [Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
      rfl }
  have hu : AnalyticAt ℝ (fun y => (exp C * exp (L y)).trace.re) x :=
    (T.analyticAt _).comp ((exp_analytic (𝕂 := ℝ) (L x)).comp (L.analyticAt x))
  exact (analyticAt_log (Complex.pos_iff.mp (trace_exp_pos hC (hL x))).1).comp (f := fun y => (exp C * exp (L y)).trace.re) hu

theorem joint_exp_frame [Nonempty I] {C M : Matrix I I ℂ} (hC : C.IsHermitian)
    (hM : M.IsHermitian) :
    ∃ w a : I → ℝ, (∀ i, 0 < w i) ∧
      (∀ t : ℝ, (exp C * exp (t • M)).trace.re = ∑ i, w i * Real.exp (a i * t)) ∧
      ((∀ i j, a i = a j) → ∃ c : ℂ, exp M = c • (1 : Matrix I I ℂ)) := by
  let A : Matrix I I ℂ := hM.eigenvectorUnitary
  let U : (Matrix I I ℂ)ˣ := ⟨A,Aᴴ,Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2,
    Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2⟩
  let a : I → ℝ := hM.eigenvalues
  let B := Aᴴ * exp C * A
  have hp : (exp C).PosDef := by
    apply Matrix.isStrictlyPositive_iff_posDef.mp
    exact ⟨(show IsSelfAdjoint C from hC).exp_nonneg, Matrix.isUnit_exp C⟩
  have hB : B.PosDef := hp.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit U.isUnit)
  have e (t : ℝ) : exp (t • M) =
      A * diagonal (fun i => (Real.exp (a i*t) : ℂ)) * Aᴴ := by
    have h : M = A * diagonal (Complex.ofReal ∘ a) * Aᴴ := hM.spectral_theorem
    rw [h,← Matrix.smul_mul,← Matrix.mul_smul,← diagonal_smul]
    have hu : exp (A * diagonal (t • (Complex.ofReal ∘ a)) * Aᴴ) =
        A * exp (diagonal (t • (Complex.ofReal ∘ a))) * Aᴴ :=
      Matrix.exp_units_conj U _
    rw [hu,Matrix.exp_diagonal]
    congr 3
    funext i
    rw [Pi.coe_exp,Pi.smul_apply,Complex.real_smul,Function.comp_apply,
      ← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp,Complex.ofReal_mul,mul_comm]
  refine ⟨fun i => (B i i).re,a,fun i => (Complex.pos_iff.mp hB.diag_pos).1,?_,?_⟩
  · intro t
    rw [e,← Matrix.mul_assoc,trace_mul_comm _ Aᴴ,← Matrix.mul_assoc,← Matrix.mul_assoc]
    change (B * diagonal _).trace.re = _
    simp only [trace,diag_apply,mul_diagonal,Complex.re_sum,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  · intro h
    let i := Classical.arbitrary I
    let c : ℂ := Real.exp (a i)
    have hd : diagonal (fun j => (Real.exp (a j*1) : ℂ)) = c • (1 : Matrix I I ℂ) := by
      ext j k
      by_cases hjk : j = k
      · subst k
        simp [h j i,c]
      · simp [hjk]
    refine ⟨c,?_⟩
    have he := e 1
    rw [one_smul,hd,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      show A*Aᴴ = 1 from U.mul_inv] at he
    exact he

variable [Nonempty I] [Nonempty J] (W : Submodule ℝ (Pair I J)) (C : Pair I J)
    {U : Set W} {r : ℝ}

theorem joint_continue_ratio (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W)
    (hu : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ x ∈ U, Real.log (exp C.1 * exp x.val.1).trace.re =
      r * Real.log (exp C.2 * exp x.val.2).trace.re) (x : W) :
    Real.log (exp C.1 * exp x.val.1).trace.re =
      r * Real.log (exp C.2 * exp x.val.2).trace.re := by
  let L : W →L[ℝ] Sq I := (ContinuousLinearMap.fst ℝ (Sq I) (Sq J)).comp W.subtypeL
  let R : W →L[ℝ] Sq J := (ContinuousLinearMap.snd ℝ (Sq I) (Sq J)).comp W.subtypeL
  let f (y : W) := Real.log (exp C.1 * exp (L y)).trace.re
  let g (y : W) := r * Real.log (exp C.2 * exp (R y)).trace.re
  have hf : AnalyticOnNhd ℝ f Set.univ :=
    fun y _ => joint_trace_log_analytic hc.1 L (fun z => (hs z).1) y
  have hg : AnalyticOnNhd ℝ g Set.univ :=
    fun y _ => analyticAt_const.mul (joint_trace_log_analytic hc.2 R (fun z => (hs z).2) y)
  obtain ⟨y,hy⟩ := hne
  have he : f = g := hf.eq_of_eventuallyEq hg
    (Filter.eventually_of_mem (hu.mem_nhds hy) (fun z hz => hl z hz))
  exact congrFun he x

theorem joint_rational (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W)
    (hu : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ x ∈ U, Real.log (exp C.1 * exp x.val.1).trace.re =
      r * Real.log (exp C.2 * exp x.val.2).trace.re)
    (D : W) (hd : ¬∃ c : ℂ, exp D.val.1 = c • (1 : Sq I)) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧ p ≤ Fintype.card I - 1 ∧
      q ≤ Fintype.card J - 1 ∧ r = (p:ℝ)/q := by
  obtain ⟨w,a,hw,he,hf⟩ := joint_exp_frame hc.1 (hs D).1
  obtain ⟨v,b,hv,hy,_⟩ := joint_exp_frame hc.2 (hs D).2
  have ha : ∃ i j, a i ≠ a j := by
    by_contra! eq
    exact hd (hf eq)
  have h (t : ℝ) : Real.log (∑ i, w i * Real.exp (a i * t)) =
      r * Real.log (∑ j, v j * Real.exp (b j * t)) := by
    rw [← he,← hy]
    exact joint_continue_ratio W C hc hs hu hne hl (t • D)
  obtain ⟨p,q,hc',hr,hp,lp,hq,lq⟩ := JointDegree.degree_of_logs hw ha hv h
  exact ⟨p,q,hp,hq,hc',by omega,by omega,hr⟩

omit [Nonempty I] [Nonempty J] [DecidableEq J] [Fintype J] in
theorem joint_nonconstant {τ : Type} (H : W) (D : τ → W) (X : τ → Sq I)
    (hx : ∀ i, X i = JointTransport.row C.1 H.val.1 (D i).val.1)
    (tr : ∀ i, (X i).trace = 1) (diff : ∃ i j, X i ≠ X j) :
    ∃ i, ¬∃ c : ℂ, exp (D i).val.1 = c • (1 : Sq I) := by
  by_contra! h
  let M := exp C.1 * exp ((1/2:ℝ) • H.val.1) * exp ((1/2:ℝ) • H.val.1)
  have normalized (k : τ) : ∃ c : ℂ, X k = c • M ∧ c * M.trace = 1 := by
    obtain ⟨c,hc⟩ := h k
    have eq : X k = c • M := by
      rw [hx,JointTransport.row,hc,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
    have ht := tr k
    rw [eq,trace_smul,smul_eq_mul] at ht
    exact ⟨c,eq,ht⟩
  obtain ⟨i,j,hij⟩ := diff
  obtain ⟨b,hb,eb⟩ := normalized i
  obtain ⟨c,hc,ec⟩ := normalized j
  have hn : M.trace ≠ 0 := right_ne_zero_of_mul_eq_one eb
  exact hij (by rw [hb,hc,mul_right_cancel₀ hn (eb.trans ec.symm)])

theorem joint_rational_blocks {τ : Type} (hc : C.1.IsHermitian ∧ C.2.IsHermitian)
    (hs : JointSelf W) (hb : ClosedBrackets W)
    (central : ∀ x : W, Commute C (x : Pair I J)) (hu : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ x ∈ U, Real.log (exp C.1 * exp x.val.1).trace.re =
      r * Real.log (exp C.2 * exp x.val.2).trace.re)
    (H : W) (D : τ → W) (X : τ → Sq I) (Y : τ → Sq J)
    (hx : ∀ i, X i = JointTransport.row C.1 H.val.1 (D i).val.1)
    (hy : ∀ i, Y i = JointTransport.row C.2 H.val.2 (D i).val.2)
    (tr : ∀ i, (X i).trace = 1) (diff : ∃ i j, X i ≠ X j) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧ p ≤ Fintype.card I - 1 ∧
      q ≤ Fintype.card J - 1 ∧ r = (p:ℝ)/q ∧
      ∃ (F : Sq (Fin q → I) →ₗ[ℂ] Sq (Fin p → J)) (R : Sq (Fin p → J) →ₗ[ℂ] Sq (Fin q → I)),
        Channel F ∧ Channel R ∧ ∀ i, F (JointPowers.copies (X i) q) = JointPowers.copies (Y i) p ∧
          R (JointPowers.copies (Y i) p) = JointPowers.copies (X i) q := by
  obtain ⟨i,hi⟩ := joint_nonconstant W C H D X hx tr diff
  obtain ⟨p,q,hp,hq,cop,lp,lq,hr⟩ := joint_rational W C hc hs hu hne hl (D i) hi
  refine ⟨p,q,hp,hq,cop,lp,lq,hr,?_⟩
  rw [hr] at hl
  exact (JointPowers.rational_blocks W C q p hq hp hc hs hb central hu hne hl H D X Y hx hy).2

end LieMemory
