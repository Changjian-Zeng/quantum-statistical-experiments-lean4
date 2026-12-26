import MomentConclusion

noncomputable section
namespace SphereCalculus
open SphereMoments CongruentForms CircleLimits MeasureTheory

variable {D : Type} [Fintype D]

def powerPair (a b : D → ℕ) (z : D → ℂ) : ℂ :=
  (∏ i, z i ^ a i) * star (∏ i, z i ^ b i)

theorem power_word [DecidableEq D] (a : D → ℕ) {m : ℕ} (h : ∑ i, a i = m) :
    ∃ w : Fin m → D, wordType w = a := by
  let e : Fin m ≃ (Σ i : D, Fin (a i)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, h])
  refine ⟨fun k => (e k).1, funext fun i => ?_⟩
  have s := e.sum_comp (fun u => if u.1 = i then (1 : ℕ) else 0)
  rw [Fintype.sum_sigma] at s
  refine Eq.trans ?_ (s.trans ?_)
  · simp [wordType]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      simp [ne]
    · simp

variable [Nonempty D] [DecidableEq D]

theorem raw_power (a b : D → ℕ) (eq : ∑ i, a i = ∑ i, b i) :
    ((areaMass D).toReal : ℂ) / 2 *
      (((∑ i, a i) + Fintype.card D - 1).factorial : ℂ) *
      (∫ z, powerPair a b z ∂directions D) =
    if a = b then (Real.pi : ℂ)^Fintype.card D * ∏ i, ((a i).factorial : ℂ) else 0 := by
  obtain ⟨w, u⟩ := power_word a rfl
  obtain ⟨v, t⟩ := power_word b eq.symm
  have q : wordPair w v = powerPair a b := by
    funext z
    rw [wordPair, wordVector, wordVector, word_prod, word_prod, u, t, powerPair]
  have h := raw_frame w v
  rw [← frame_factor, q, u, t, Nat.add_comm (Fintype.card D),
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat] at h
  refine Eq.trans ?_ h
  ring

theorem power_moment (a b : D → ℕ) (eq : ∑ i, a i = ∑ i, b i) :
    (∫ z, powerPair a b z ∂directions D) =
      if a = b then (((Fintype.card D - 1).factorial : ℂ) * (∏ i, ((a i).factorial : ℂ))) /
        (((∑ i, a i) + Fintype.card D - 1).factorial : ℂ) else 0 := by
  let _ := directions_prob D
  have c := raw_power (D := D) 0 0 rfl
  simp [powerPair, integral_const, probReal_univ] at c
  have h := raw_power a b eq
  have u : ((areaMass D).toReal : ℂ) / 2 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (area_positive D).ne') (by norm_num)
  have v : (((∑ i, a i) + Fintype.card D - 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  split_ifs at h ⊢ with p
  · apply (eq_div_iff v).mpr
    apply mul_left_cancel₀ u
    rw [← c] at h
    exact (show _ = _ by rw [mul_comm _ (((∑ i, a i) + Fintype.card D - 1).factorial : ℂ),
      ← mul_assoc]).trans (h.trans (mul_assoc _ _ _))
  · exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero u v)

end SphereCalculus

#print axioms SphereCalculus.powerPair
#print axioms SphereCalculus.power_word
#print axioms SphereCalculus.raw_power
#print axioms SphereCalculus.power_moment
