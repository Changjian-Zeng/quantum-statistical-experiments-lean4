import CtTrimInstrument
import CtWords
import CtPositive

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ENNReal

variable {I J T W U D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype W] [DecidableEq U] [Fintype D] [DecidableEq D]
  {X : T → Sq I} {Y : T → Sq J} {B : D → Sq J}

theorem trim_prepare (F : Sq I) (hf : F.PosSemidef) (τ : Sq J) (hτ : IsQuantumState τ) :
    ∃ P : CPMap I J, P.krausSum = F ∧ ∀ X, P.apply X = (F*X).trace • τ := by
  obtain ⟨L,hl⟩ := constant_state_channel I τ hτ
  obtain ⟨S,hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf.nonneg
  rw [Matrix.star_eq_conjTranspose] at hS
  obtain ⟨P,hP,hp,_⟩ := trim_precompose L.toCPMap S
  refine ⟨P,?_,fun A => ?_⟩
  · rw [hP,show L.toCPMap.krausSum = 1 from L.trace_preserving,Matrix.mul_one,hS]
  rw [hp,show L.toCPMap.apply _ = _ from hl _,trace_mul_cycle,hS]

omit [DecidableEq J] in
theorem trim_tag_mem (a : W → U) (E : U → Sq J) (Z : W → Sq J)
    (h : ∀ w, E (a w) * Z w = Z w) (u : U) :
    E u * ByTag a Z u = ByTag a Z u := by
  dsimp only
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases hu : a w = u
  · subst u
    simp only [ite_true,h]
  simp only [ite_eq_right hu,Matrix.mul_zero]

omit [DecidableEq J] [Fintype J] in
theorem trim_tag_zero (a : W → U) (Z : W → Sq J) (u : U) (h : ∀ w, a w = u → Z w = 0) :
    ByTag a Z u = 0 := by
  refine sum_eq_zero fun w _ => ?_
  by_cases hw : a w = u
  · rw [ite_eq_left hw,h w hw]
  rw [ite_eq_right hw]

theorem trim_backup [Fintype T] [Nonempty D] (hx : ∀ i, IsQuantumState (X i))
    (hr : 0 < freeRate X Y) (hb : Slots Y B) :
    ∃ b : ℕ, 0 < b ∧ ∀ k : ℕ,
      ∃ V : (Fin k → D) → CPMap (Fin b → I) (Fin k → J), (∑ u, (V u).krausSum) = 1 ∧
        (∀ u ρ, SlotTensor (B ∘ u) * (V u).apply ρ = (V u).apply ρ) ∧
        ∀ i u, (∃ j, B (u j) * Y i = 0) → (V u).apply (tensorPowerMat (X i) b) = 0 := by
  obtain ⟨b,hb',p,⟨Φ,hΦ⟩,_,_,hp,_⟩ := central_reserve hx hr hb
  obtain ⟨F,hF,hs,hR⟩ := QuantumErasure.effects_of_channel Φ
  refine ⟨b,hb',fun k => ?_⟩
  choose P hP h using fun d => trim_prepare (F d) (hF d) _
    (tensorPowerMat_isQuantumState (slot_state hb d) k)
  let f : D → (Fin k → D) := fun d _ => d
  obtain ⟨V,hV,hv⟩ := trim_tagged f P
  refine ⟨V,?_,?_,?_⟩
  · simp only [hV]
    rw [by_tag_sum]
    simp only [hP,hs]
  · intro u ρ
    rw [hv]
    refine trim_tag_mem f (fun v => SlotTensor (B ∘ v)) _ (fun d => ?_) u
    have he : SlotTensor (B ∘ f d) = tensorPowerMat (B d) k := by
      ext
      rw [tensorPowerMat_apply]
      rfl
    rw [he,h,Matrix.mul_smul,tensorPowerMat_mul,Matrix.mul_smul,hb.idem]
  rintro i u ⟨j,hj⟩
  rw [hv]
  refine trim_tag_zero f _ u fun d hd => ?_
  subst u
  rw [h,hR,hΦ]
  simp only [diagonal_apply_eq,hp i d hj,zero_smul]

end CentralTargetRates
