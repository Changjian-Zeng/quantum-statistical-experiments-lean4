import CtTrimBackup

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ENNReal

variable {I J T W U D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype W] [Fintype U] [DecidableEq U] [Fintype D]
  {X : T → Sq I} {Y : T → Sq J} {B : D → Sq J}

theorem trim_projection_channel (E : Sq J) (hs : Eᴴ = E) (hi : E*E = E)
    (τ : Sq J) (ht : IsQuantumState τ) (hfix : E*τ = τ) :
    ∃ L : CPTPMap J J, (∀ A, E * L.apply A = L.apply A) ∧
      ∀ A : Sq J, A.PosSemidef → E * A = A → L.apply A = A := by
  let P : CPMap J J := ⟨1,fun _ => E⟩
  have hp : P.krausSum = E := by simp [P,CPMap.krausSum,hs,hi]
  have h : (1-E)ᴴ * (1-E) = 1-E := by
    rw [conjTranspose_sub,conjTranspose_one,hs,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]
  obtain ⟨Q,hQ,hq⟩ := trim_prepare (1-E)
    (h ▸ posSemidef_conjTranspose_mul_self (1-E)) τ ht
  obtain ⟨L,hl⟩ := merge_cp_branches P Q (by rw [hp,hQ,add_sub_cancel])
  have he (A : Sq J) : L.apply A = E*A*E + ((1-E)*A).trace • τ := by
    rw [hl,hq]
    simp only [P,CPMap.apply,Fintype.sum_unique,hs]
  refine ⟨L,fun A => ?_,fun A ha he' => ?_⟩
  · rw [he,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hi,
      Matrix.mul_smul,hfix]
  have ha' := congrArg Matrix.conjTranspose he'
  rw [conjTranspose_mul,ha.1.eq,hs] at ha'
  rw [he,Matrix.sub_mul,Matrix.one_mul,he',ha',sub_self,trace_zero,zero_smul,add_zero]

theorem trim_slot_states (hb : Slots Y B) (k : ℕ) :
    ∃ σ : (Fin k → D) → Sq (Fin k → J), (∀ u, IsQuantumState (σ u)) ∧
    ∀ u, SlotTensor (B ∘ u) * σ u = σ u := by
  let r := fun d => (B d).trace⁻¹ • B d
  refine ⟨fun u => SlotTensor (r ∘ u),fun _ => slot_tensor_state _ (fun _ => slot_state hb _),?_⟩
  intro u
  simp only [slot_tensor_mul,r,Function.comp_def,Matrix.mul_smul,hb.idem]

structure TrimClose (A B : Sq J) (b : ℝ) : Prop where
  half : 2 * halfTrace (A-B) ≤ b
  norm : ‖A-B‖ ≤ b
  tr : |A.trace.re - B.trace.re| ≤ b

theorem trim_close {A B : Sq J} {b : ℝ} (h : SplitCost (B-A) b) : TrimClose A B b := by
  obtain ⟨P,Q,hP,hQ,he,ht⟩ := h
  have h' : A-B = Q-P := by rw [← neg_sub B A,he,neg_sub]
  have hh := split_trace_bound (show SplitCost (A-B) b from
    ⟨Q,P,hQ,hP,h',by rwa [add_comm]⟩)
  refine ⟨hh,(norm_le_twice_halfTrace _).trans hh,?_⟩
  rw [← Complex.sub_re,← trace_sub,h',trace_sub,Complex.sub_re]
  have h₁ := (Complex.nonneg_iff.mp hP.trace_nonneg).1
  have h₂ := (Complex.nonneg_iff.mp hQ.trace_nonneg).1
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem split_post (L : CPTPMap J J) {A : Sq J} {b : ℝ} (h : SplitCost A b) :
    SplitCost (L.apply A) b := by
  obtain ⟨P,Q,hP,hQ,rfl,ht⟩ := h
  exact ⟨_,_,L.apply_posSemidef hP,L.apply_posSemidef hQ,
    L.apply_sub _ _,by rwa [L.apply_trace,L.apply_trace]⟩

theorem trim_post_close (L : CPTPMap J J) {A X Y Z : Sq J} (hs : (A+X).PosSemidef)
    (hf : L.apply (A+X) = A+X) (ht : (A+X).trace.re ≤ 1)
    (hz : Z.PosSemidef) (ht' : Z.trace.re ≤ 1) {ξ : ℝ} (hx : 0 ≤ ξ) (hx' : ξ ≤ 1)
    {r : ℂ} (hr : 0 ≤ r) (hu : r.re ≤ 2*ξ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ ξ)
    (h : SplitCost (X-Y) d) :
    TrimClose (L.apply (((1-ξ:ℝ):ℂ) • (A+Y) + r • Z)) (A+X) (4*ξ) := by
  have hh := split_post L (trim_scale_split A X Y Z hs hz hx hx' hr hd h)
  rw [L.apply_sub,hf] at hh
  apply trim_close
  refine split_mono hh ?_
  have h₁ := mul_le_of_le_one_right hx ht
  have h₂ := mul_le_of_le_one_right (Complex.nonneg_iff.mp hr).1 ht'
  linarith

end CentralTargetRates
