import RowBlend
import MixtureScale.Observations

noncomputable section
namespace RowCompare
open QuantumCommon RowLists ListSpectrum
open scoped Classical ENNReal
set_option maxHeartbeats 2200000
variable {T : Type} {X : Table T}

theorem layer_same {p : ℝ} (hp : p ∈ MixtureScale.I) (A : Laws X) :
    layer (blend p A A) = layer A := by
  rw [layer_blend hp,← add_mul,← coef_add X (sub_nonneg.mpr hp.2) hp.1,
    sub_add_cancel,coef_one,one_mul]

theorem layer_symm {p : ℝ} (hp : p ∈ MixtureScale.I) (A B : Laws X) :
    layer (blend p A B) = layer (blend (1-p) B A) := by
  have l : 1-p ∈ MixtureScale.I := ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
  rw [layer_blend hp,layer_blend l,sub_sub_cancel,add_comm]

theorem layer_segment {p q r : ℝ} (hp : p ∈ MixtureScale.I) (hq : q ∈ MixtureScale.I)
    (hr : r ∈ MixtureScale.I) (A B : Laws X) :
    layer (blend p (blend q A B) (blend r A B)) =
      layer (blend ((1-p)*q+p*r) A B) := by
  have h1 := sub_nonneg.mpr hp.2
  have h2 := sub_nonneg.mpr hq.2
  have h3 := sub_nonneg.mpr hr.2
  have h4 : (1-p)*q+p*r ∈ MixtureScale.I := by
    refine ⟨add_nonneg (mul_nonneg h1 hq.1) (mul_nonneg hp.1 hr.1),?_⟩
    linarith [mul_le_of_le_one_right h1 hq.2,mul_le_of_le_one_right hp.1 hr.2]
  rw [layer_blend hp,layer_blend hq,layer_blend hr,layer_blend h4,
    show 1-((1-p)*q+p*r) = (1-p)*(1-q)+p*(1-r) by ring,
    coef_add _ (mul_nonneg h1 h2) (mul_nonneg hp.1 h3),
    coef_add _ (mul_nonneg h1 hq.1) (mul_nonneg hp.1 hr.1),
    coef_mul _ h1 h2,coef_mul _ hp.1 h3,coef_mul _ h1 hq.1,coef_mul _ hp.1 hr.1]
  ring

def readValue (f : Table T → ℝ) (A : Laws X) := f A.val

theorem blend_mono {f : Table T → ℝ} (hf : Stable X f)
    {p : ℝ} (hp : p ∈ MixtureScale.J) (A B C : Laws X) (le : readValue f B ≤ readValue f C) :
    readValue f (blend p A B) ≤ readValue f (blend p A C) := by
  have l := record_joint hp A B
  have r := record_joint hp A C
  rw [add_comm] at l r
  exact (hf.bound _ _ _ _ B.property C.property (blend p A B).property
    (blend p A C).property _ _ l r le).1

theorem stable_readings [Fintype T] (hx : shared X) {f : Table T → ℝ} (hf : Stable X f) :
    MixtureScale.Readings (readValue f) blend (couple hx) := by
  have h := hf.toNormalized
  refine ⟨fun A => h.pos _ A.property,?_,⟨⟨_,domain_origin hx⟩,h.unit⟩,
    fun A B => h.add _ A.property _ B.property,?_,?_,?_,?_,?_,?_,
    fun p hp A B C => blend_mono hf hp A B C⟩
  · refine ⟨⟨_,domain_zero hx⟩,?_⟩
    change f (vac T) = 0
    have e := normalized_word hx h (domain_origin hx) 0
    rw [Nat.cast_zero,zero_mul] at e
    have u : point (vac T) = point (word X 0) := by rw [point_word,zero_smul]; rfl
    exact le_antisymm ((h.mono _ (domain_zero hx) _ (domain_word hx (domain_origin hx) 0)
      u.le).trans_eq e) (h.pos _ (domain_zero hx))
  · intro A B
    simp [blend]
  · intro A B
    simp [blend]
  · exact fun p hp A => layer_eq (layer_same hp A) h
  · exact fun p hp A B => layer_eq (layer_symm hp A B) h
  · exact fun p hp q hq r hr A B => layer_eq (layer_segment hp hq hr A B) h
  intro p hp A B C
  apply layer_eq _ h
  rw [layer_blend hp,layer_couple,layer_couple,layer_couple,layer_blend hp]
  ring

end RowCompare

#print axioms RowCompare.layer_same
#print axioms RowCompare.layer_symm
#print axioms RowCompare.layer_segment
#print axioms RowCompare.readValue
#print axioms RowCompare.blend_mono
#print axioms RowCompare.stable_readings
