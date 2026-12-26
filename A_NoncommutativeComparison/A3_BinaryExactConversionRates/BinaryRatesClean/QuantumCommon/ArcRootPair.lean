import UseExchange

/-! Scalar coordinates for the two roots of a positive definite pencil
with identity leading coefficient. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1400000

variable {B : Sq (Fin 2)}

def arcRootSum (B : Sq (Fin 2)) : ℝ := 1 + B.det.re - (B - 1).det.re

def arcRootDisc (B : Sq (Fin 2)) : ℝ := arcRootSum B ^ 2 - 4 * B.det.re

def arcRootLo (B : Sq (Fin 2)) : ℝ := (arcRootSum B - Real.sqrt (arcRootDisc B)) / 2

def arcRootHi (B : Sq (Fin 2)) : ℝ := (arcRootSum B + Real.sqrt (arcRootDisc B)) / 2

private theorem arcRoot_pair (hb : B.PosDef) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      (∀ z : ℝ, (B - (z:ℂ) • (1 : Sq (Fin 2))).det = ((x:ℂ)-z) * ((y:ℂ)-z)) ∧
      arcRootSum B = x + y ∧ arcRootDisc B = (x-y)^2 ∧
      (x = y → B = (x:ℂ) • (1 : Sq (Fin 2))) := by
  obtain ⟨x,y,hx,hy,h,g⟩ := Consumer.pencilRoots PosDef.one hb
  simp only [det_one,one_mul] at h
  have e₀ : B.det.re = x*y := by
    simpa using congrArg Complex.re (h 0)
  have e₁ : (B-1).det.re = (x-1)*(y-1) := by
    simpa [← Complex.ofReal_sub,← Complex.ofReal_mul] using congrArg Complex.re (h 1)
  have hs : arcRootSum B = x + y := by rw [arcRootSum,e₀,e₁]; ring
  refine ⟨x,y,hx,hy,h,hs,?_,?_⟩
  · rw [arcRootDisc,hs,e₀]
    ring
  · intro e
    have hg := g 1 x 0 (by simp [Real.exp_log hx]) (by simp [← e, Real.exp_log hx])
    have he := hasMean_unique (hasMean_from_one hb 1) hg
    simpa only [mpow_one hb,Complex.ofReal_zero,zero_smul,add_zero] using he

theorem arcRoot_disc_pos (hb : B.PosDef) (hn : ∀ x : ℝ, B ≠ (x:ℂ) • (1 : Sq (Fin 2))) :
    0 < arcRootDisc B := by
  obtain ⟨x,y,_,_,_,_,hd,he⟩ := arcRoot_pair hb
  rw [hd]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun e => hn x (he e)))

theorem arcRoot_pair_values (hb : B.PosDef) :
    0 < arcRootLo B ∧ 0 < arcRootHi B ∧
    (B - (arcRootLo B:ℂ) • (1 : Sq (Fin 2))).det = 0 ∧
    (B - (arcRootHi B:ℂ) • (1 : Sq (Fin 2))).det = 0 := by
  obtain ⟨x,y,hx,hy,h,hs,hd,_⟩ := arcRoot_pair hb
  rw [h,h,arcRootLo,arcRootHi,hd,hs,Real.sqrt_sq_eq_abs]
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy),show (x+y - -(x-y))/2 = x by ring,
      show (x+y + -(x-y))/2 = y by ring]
    simp [hx,hy]
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy),show (x+y - (x-y))/2 = y by ring,
      show (x+y + (x-y))/2 = x by ring]
    simp [hx,hy]

theorem arcRoot_lt (hd : 0 < arcRootDisc B) : arcRootLo B < arcRootHi B := by
  unfold arcRootLo arcRootHi
  linarith [Real.sqrt_pos.mpr hd]

end QuantumCommon
