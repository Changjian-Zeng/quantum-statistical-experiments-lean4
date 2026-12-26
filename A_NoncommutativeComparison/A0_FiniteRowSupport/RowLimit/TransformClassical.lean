import TransformReal
import RowMask

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}

open RowSpectrum
variable [Fintype T]

theorem exponential_form (hx : shared X) {f : Table T → ℝ} (hf : Stable X f)
    {c : ℝ} (hc : c ≠ 0) (he : AffineRule X (fun Y => Real.exp (c*f Y))) :
    ∃ g, basic X g ∧ 0 < g X ∧ ∀ Y ∈ domain X, f Y = g Y / g X := by
  obtain ⟨F,pos,unit,mul,sum,eval,h|h⟩ := real_character hx hf hc he
  · obtain ⟨m,hup,hm⟩ := RowMask.low_character hx F pos unit mul sum h.1 h.2
    have e (Y : Table T) (hy : Y ∈ domain X) : -Real.log (low m Y) = -c * f Y := by
      rw [← hm Y hy,eval,Real.log_exp,neg_mul]
    have l := h.2
    rw [eval,hf.unit,mul_one,Real.exp_lt_one_iff] at l
    refine ⟨fun Y => -Real.log (low m Y),.inl ⟨m,hup,rfl⟩,?_,?_⟩
    · dsimp; rw [e X (domain_origin hx),hf.unit,mul_one]
      exact neg_pos.mpr l
    intro Y hy
    dsimp; rw [e Y hy,e X (domain_origin hx),hf.unit,mul_one,mul_div_cancel_left₀ _ (neg_ne_zero.mpr hc)]
  obtain ⟨i,w,q,hi,hw,hq,hm⟩ := RowMask.high_character hx F pos unit mul sum h.1 h.2
  have e (Y : Table T) (hy : Y ∈ domain X) : Real.log (high i w q Y) = c * f Y := by
    rw [← hm Y hy,eval,Real.log_exp]
  have l := h.2
  rw [eval,hf.unit,mul_one,Real.one_lt_exp_iff] at l
  refine ⟨fun Y => Real.log (high i w q Y),.inr ⟨i,w,hi,hw,.inl ⟨q,hq,rfl⟩⟩,?_,?_⟩
  · dsimp; rw [e X (domain_origin hx),hf.unit,mul_one]
    exact l
  intro Y hy
  dsimp; rw [e Y hy,e X (domain_origin hx),hf.unit,mul_one,mul_div_cancel_left₀ _ hc]

theorem H_character (s : Scale X) : RowMask.Character (H s) :=
  ⟨⟨H_one s,H_sum s⟩,H_pos s,H_prod s⟩

theorem H_scalar (s : Scale X) {p : ℝ} (hp : 0 < p) :
    H s (state (weight X p hp)) = p :=
  (H_character s).scalar_eq hp

theorem H_balanced {s : Scale X} (hd : s.d = 0) {A B : System X}
    (e : totalMass A = totalMass B) : H s A = H s B := by
  have hk : density A = density B := by
    unfold density
    exact relabel_eq (Equiv.refl Unit) (fun i _ => congrFun e i)
  simp only [H_split s A,H_split s B,J,hd,hk,zero_mul]

end RowTransform

#print axioms RowTransform.exponential_form
#print axioms RowTransform.H_character
#print axioms RowTransform.H_scalar
#print axioms RowTransform.H_balanced
