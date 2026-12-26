import QuantumSpectral.EffectDomain
import QuantumSpectral.Rounding

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}


def Allows (U V : Set (Mat (Fin m))) (c : ℝ) : Prop :=
  ∃ T : Mat (Fin m), Eff T ∧ ∀ H ∈ U, ∀ G ∈ V, risk H G T ≤ c

def loss (U V : Set (Mat (Fin m))) : ℝ := sInf {c | Allows U V c}

def IsPositiveFamily (U : Set (Mat (Fin m))) : Prop := ∀ H ∈ U, H.PosSemidef

variable {U V : Set (Mat (Fin m))} (hu : IsPositiveFamily U) (hv : IsPositiveFamily V)
    (nu : U.Nonempty) (nv : V.Nonempty)

theorem risk_nonnegative {H G T : Mat (Fin m)} (hh : H.PosSemidef) (hg : G.PosSemidef)
    (ht : Eff T) : 0 ≤ risk H G T :=
  add_nonneg (trace_pair hh ht.2) (trace_pair hg ht.1)

include hu hv nu nv in
theorem Allows.loss_le {c : ℝ} (h : Allows U V c) : loss U V ≤ c := by
  apply csInf_le _ h
  obtain ⟨H,hH⟩ := nu
  obtain ⟨G,hG⟩ := nv
  refine ⟨0,?_⟩
  rintro x ⟨T,ht,k⟩
  exact (risk_nonnegative (hu H hH) (hv G hG) ht).trans (k H hH G hG)

include hu hv in
theorem round_rows (X Y : Mat (Fin m)) (h : X+Y=1) {a b : ℝ}
    (l : ∀ H ∈ U, (Xᴴ*H*X).trace.re ≤ a) (r : ∀ G ∈ V, (Y*G*Yᴴ).trace.re ≤ b) :
    Allows U V (2*(a+b)) := by
  obtain ⟨T,ht,l',r'⟩ := simultaneous X Y h
  refine ⟨T,ht,fun H hH G hG => ?_⟩
  unfold risk
  linarith [l' H (hu H hH),r' G (hv G hG),l H hH,r G hG]

include hu hv in
theorem from_rows (X Y : Mat (Fin m)) (h : X+Y=1) {c : ℝ}
    (k : ∀ H ∈ U, ∀ G ∈ V, (Xᴴ*H*X).trace.re + (Y*G*Yᴴ).trace.re ≤ c) :
    Allows U V (2*c) := by
  obtain ⟨T,ht,l',r'⟩ := simultaneous X Y h
  refine ⟨T,ht,fun H hH G hG => ?_⟩
  unfold risk
  linarith [l' H (hu H hH),r' G (hv G hG),k H hH G hG]

include hu hv nu nv in
theorem to_rows {c : ℝ} (h : Allows U V c) :
    ∃ X Y : Mat (Fin m), X+Y=1 ∧
      (∀ H ∈ U, (Xᴴ*H*X).trace.re ≤ c) ∧ (∀ G ∈ V, (Y*G*Yᴴ).trace.re ≤ c) := by
  obtain ⟨H,hH⟩ := nu
  obtain ⟨G,hG⟩ := nv
  obtain ⟨T,ht,h⟩ := h
  refine ⟨1-T,T,sub_add_cancel _ _,fun A ha => ?_,fun B hb => ?_⟩
  · exact (le_add_of_nonneg_right (Complex.nonneg_iff.mp
      ((hv _ hG).mul_mul_conjTranspose_same T).trace_nonneg).1).trans
      ((effect_energy ht (hu _ ha) (hv _ hG)).trans (h A ha G hG))
  · exact (le_add_of_nonneg_left (Complex.nonneg_iff.mp
      ((hu _ hH).conjTranspose_mul_mul_same (1-T)).trace_nonneg).1).trans
      ((effect_energy ht (hu _ hH) (hv _ hb)).trans (h H hH B hb))

include hu hv nu nv in
theorem path_upper (X Y : Mat (Fin m)) (h : X+Y=1) {p a : ℝ}
    (l : ∀ H ∈ U, (Xᴴ*H*X).trace.re ≤ p*a) (r : ∀ G ∈ V, (Y*G*Yᴴ).trace.re ≤ p*a) :
    loss U V ≤ 4*p*a := by
  have z := Allows.loss_le hu hv nu nv (round_rows hu hv X Y h l r)
  linarith

end QuantumSpectral
