import PacketBlend
import MixtureScale.Representation

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon
open RowCompare (Layer layer_plus layer_times)
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 600000
variable {L : Type}

theorem layer_same {p : ℝ} (hp : p ∈ MixtureScale.I) (A : States L) :
    layer (blend p A A) = layer A := by
  rw [layer_blend hp,← add_mul,← coef_add L (sub_nonneg.mpr hp.2) hp.1,
    sub_add_cancel,coef_one,one_mul]

theorem layer_symm {p : ℝ} (hp : p ∈ MixtureScale.I) (A B : States L) :
    layer (blend p A B) = layer (blend (1-p) B A) := by
  have l : 1-p ∈ MixtureScale.I := ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
  rw [layer_blend hp,layer_blend l,sub_sub_cancel,add_comm]

theorem layer_segment {p q r : ℝ} (hp : p ∈ MixtureScale.I) (hq : q ∈ MixtureScale.I)
    (hr : r ∈ MixtureScale.I) (A B : States L) :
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

variable {X : States L} {f : States L → ℝ}

theorem blend_mono (hf : Stable X f) {p : ℝ} (hp : p ∈ MixtureScale.J)
    (A B C : States L) (le : f B ≤ f C) : f (blend p A B) ≤ f (blend p A C) := by
  have l := mass_blend hp A B
  have r := mass_blend hp A C
  rw [add_comm] at l r
  exact (hf.bound _ _ _ _ _ _ l r le).1

theorem layer_eq (hf : Stable X f) {A B : States L} (h : layer A = layer B) :
    f A = f B := hf.congr (Layer.block.inj h)

theorem stable_readings (hf : Stable X f) : MixtureScale.Readings f blend pair := by
  refine ⟨hf.pos,⟨many X 0,?_⟩,⟨X,hf.unit⟩,hf.prod,?_,?_,?_,?_,?_,?_,
    fun p hp A B C => blend_mono hf hp A B C⟩
  · rw [hf.many_value,Nat.cast_zero,zero_mul]
  · intro A B
    simp [blend]
  · intro A B
    simp [blend]
  · exact fun p hp A => layer_eq hf (layer_same hp A)
  · exact fun p hp A B => layer_eq hf (layer_symm hp A B)
  · exact fun p hp q hq r hr A B => layer_eq hf (layer_segment hp hq hr A B)
  intro p hp A B C
  apply layer_eq hf
  rw [layer_blend hp,layer_pair,layer_pair,layer_pair,layer_blend hp]
  ring

/-- Every positive branch retaining the normalized source gives a strictly positive value.
Coincident source rows are allowed. -/
theorem blend_positive [Fintype L] (hf : Stable X f)
    (A : States L) {p : ℝ} (hp : p ∈ MixtureScale.J) :
    0 < f (blend p A X) := by
  let B := blend p A X
  let : Nonempty X.val.val.D := X.val.property
  obtain ⟨n,_,h⟩ := faithful_preparation (states_valid B) (states_faithful X)
    (fun _ _ e => blend_recover hp A X e)
  have e := hf.mono X (many B n) ((reaches_state X.val (many B n).val).mpr h)
  rw [hf.unit,hf.many_value] at e
  by_contra! neg
  exact one_pos.not_ge (e.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg))

theorem trichotomy [Fintype L] (hf : Stable X f) :
    PeakRule f ∨ AffineRule f ∨ ∃ c : ℝ, c ≠ 0 ∧ AffineRule (fun Y => Real.exp (c * f Y)) := by
  have r := stable_readings hf
  obtain ⟨M,h,ev⟩ := MixtureScale.readings r
  rcases MixtureScale.representation h with l|u|⟨_,a|⟨c,hc,w⟩⟩
  · obtain ⟨A,hA⟩ := r.zero
    have hp : (1/2:ℝ) ∈ MixtureScale.J := ⟨by norm_num,by norm_num⟩
    have e := l _ hp _ ⟨A,rfl⟩ _ ⟨X,rfl⟩
    rw [ev _ ⟨hp.1.le,hp.2.le⟩,hA,min_eq_left (r.nonneg X)] at e
    exact (blend_positive hf A hp).ne' e |>.elim
  · left
    intro p hp A B
    rw [← ev _ ⟨hp.1.le,hp.2.le⟩]
    exact u _ hp _ ⟨A,rfl⟩ _ ⟨B,rfl⟩
  · refine .inr (.inl ?_)
    intro p hp A B
    rw [← ev _ hp]
    exact a _ hp _ ⟨A,rfl⟩ _ ⟨B,rfl⟩
  refine .inr (.inr ⟨c,hc,?_⟩)
  intro p hp A B
  have e := w _ hp _ ⟨A,rfl⟩ _ ⟨B,rfl⟩
  rw [ev _ hp] at e
  exact e

end PacketSystems
