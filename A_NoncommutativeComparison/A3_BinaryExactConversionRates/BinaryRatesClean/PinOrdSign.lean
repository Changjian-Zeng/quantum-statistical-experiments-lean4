import PinOrdMinus
import PinOrdPlus
import PinOrdSplit
import PinOrdTrim

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter Topology
open JointGrid SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1600000

variable {L : Type} [Fintype L] [DecidableEq L] {w : L → ℝ} {f : Packet L → ℝ} {b : L}

theorem neg_sign (hw : ClosedPowers w) (r : ClosedReading w f)
    (hb : w b < 0) (hp : 0 < coeff w f b) (hs : ∀ i, i ≠ b → 0 < w i) :
    0 ≤ negCoeff b w (coeff w f) b := by
  let x : L → ℝ := Pi.single b 1
  have h (i : L) : exp (0:ℝ) • (1:Sq Unit) ≤ exp (x i) • (1:Sq Unit) := by
    apply smul_le_smul_of_nonneg_right _ Matrix.PosDef.one.posSemidef.nonneg
    apply exp_le_exp.mpr
    simp only [x,Pi.single_apply]
    split <;> simp
  have e : f (factors b (scalarInput (fun _ => 0))) ≤ f (factors b (scalarInput x)) :=
    neg_mono hw r hb hp hs (fun _ => Matrix.PosDef.one.smul (exp_pos _))
      (fun _ => Matrix.PosDef.one.smul (exp_pos _)) h
  rw [neg_value hw r,neg_value hw r,exp_le_exp] at e
  simpa [x,Pi.single_apply] using e

theorem neg_degree_axis (hw : ClosedPowers w) (r : ClosedReading w f)
    (hb : w b < 0) (hp : ∀ i, 0 < coeff w f i) (hs : ∀ i, i ≠ b → 0 < w i) :
    NegDegree b w (negCoeff b w (coeff w f)) := by
  refine ⟨hb,hs,?_,neg_sign hw r hb (hp b) hs,?_⟩
  · intro i hi
    rw [negCoeff,ite_eq_right hi]
    exact div_pos (hp i) (hs i hi)
  · have eq : (∑ i ∈ Finset.univ.erase b, w i * negCoeff b w (coeff w f) i) =
        ∑ i ∈ Finset.univ.erase b, coeff w f i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have ne := Finset.ne_of_mem_erase hi
      rw [negCoeff,ite_eq_right ne,mul_div_cancel₀ _ (hs i ne).ne']
    rw [neg_degree,mul_div_cancel₀ _ (neg_pos.mpr hb).ne',eq,add_comm,
      Finset.sum_erase_add _ _ (Finset.mem_univ b),axis_sum r]

theorem neg_ordinary (hw : ClosedPowers w) (r : ClosedReading w f)
    (hb : w b < 0) (hp : ∀ i, 0 < coeff w f i) (hs : ∀ i, i ≠ b → 0 < w i) :
    Ordinary (negCoeff b w (coeff w f)) (fun X => f (factors b X)) := by
  refine ⟨?_,?_,fun X h => r.pos _ h,?_,?_,neg_value hw r b,?_,?_⟩
  · intro i
    by_cases e : i = b
    · rw [e]
      exact neg_sign hw r hb (hp b) hs
    rw [negCoeff,ite_eq_right e]
    exact (div_pos (hp i) (hs i e)).le
  · rw [neg_degree]
    exact div_pos (hp b) (neg_pos.mpr hb)
  · intro X Y
    rw [factors_sum,r.add]
  · intro X Y
    rw [factors_prod,r.mul]
  · intro X Y U hu hv h
    exact r.unitary (X:=factors b X) (Y:=factors b Y) U hu hv
      (form_intertwine b X Y U hu hv h)
  · intro E fe de X Y hx hy h
    exact neg_mono hw r hb (hp b) hs hx hy h

theorem active_form (hw : ClosedPowers w) (r : ClosedReading w f)
    (hp : ∀ i, 0 < coeff w f i) :
    ∃ c g T, Admissible w c g T ∧ ∀ X, f X = g (T X) := by
  by_cases h : ∀ i, 0 < w i
  · obtain ⟨ord,d⟩ := pos_ordinary hw r h hp
    refine ⟨_,_,_,⟨ord,Or.inl ⟨d,rfl⟩⟩,fun X => ?_⟩
    rw [plus_recover]
  push Not at h
  obtain ⟨j,hj⟩ := h
  have neg := lt_of_le_of_ne hj (hw j).2.2
  have pos (i : L) (ne : i ≠ j) : 0 < w i := by
    rcases lt_or_gt_of_ne (hw i).2.2 with hi|hi
    · exact (ne (split_unique r hi neg (hp i) (hp j))).elim
    · exact hi
  refine ⟨_,_,_,⟨neg_ordinary hw r neg hp pos,Or.inr
    ⟨j,neg_degree_axis hw r neg hp pos,expand_axis r neg pos,rfl⟩⟩,fun X => ?_⟩
  rw [minus_recover]

theorem closed_form (hw : ClosedPowers w) (r : ClosedReading w f) :
    ∃ (P : L → Prop) (_ : DecidablePred P), (∃ i, P i) ∧
      ∃ c g T, Admissible (selected w P) c g T ∧ ∀ X, f X = g (T (trim P X)) := by
  classical
  obtain ⟨P,hP,a,ra,h,ha⟩ := active_axes hw r
  have u : ClosedPowers (selected w P) := fun i => hw i.val
  obtain ⟨d,v,T,H,e⟩ := active_form u ra ha
  exact ⟨P,inferInstance,hP,d,v,T,H,fun X => (h X).trans (e _)⟩

end PinOrd
#print axioms PinOrd.neg_sign
#print axioms PinOrd.neg_degree_axis
#print axioms PinOrd.neg_ordinary
#print axioms PinOrd.active_form
#print axioms PinOrd.closed_form
