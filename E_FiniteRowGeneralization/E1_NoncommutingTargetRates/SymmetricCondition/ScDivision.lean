import ScTables

namespace SymmetricCondition
open Finset MvPolynomial MonomialOrder
variable {σ : Type} [Fintype σ]
local notation "Poly" => MvPolynomial σ ℂ

theorem weight_lower {w : σ → ℕ} (hw : ∀ i, 0 < w i)
    (a : σ →₀ ℕ) : a.degree ≤ Finsupp.weight w a := by
  rw [Finsupp.degree_eq_sum,Finsupp.weight_eq_sum]
  exact sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (hw i)

theorem shift_estimate {A B : ℝ} (hb : 1 ≤ B) (ha : B ≤ A)
    {w : σ → ℕ} (hw : ∀ i, 0 < w i)
    (p g G : Poly) (d r : σ →₀ ℕ) (z : ℂ)
    (hp : r + d ∈ p.support) (hz : p.coeff (r+d) = z)
    (h : A * Mass (fun a => A ^ Finsupp.weight w a) (g - monomial d 1) +
        Mass (Scale B) G ≤ A * A ^ Finsupp.weight w d) :
    let u := fun a => A ^ Finsupp.weight w a
    A * Mass u (p - monomial r z * g) + Mass (Scale B) (monomial r z * G) ≤ A * Mass u p := by
  let u (a : σ →₀ ℕ) := A ^ Finsupp.weight w a
  have ha' : 0 ≤ A := by linarith
  have hb' : 0 ≤ B := by linarith
  have hu : ∀ a, 0 ≤ u a := fun _ => pow_nonneg ha' _
  have hm : ∀ a b, u (a+b) = u a * u b := by simp [u,pow_add]
  have hd : Scale B r ≤ u r :=
    (pow_le_pow_left₀ hb' ha _).trans (pow_le_pow_right₀ (hb.trans ha) (weight_lower hw r))
  have hG : Mass (Scale B) (monomial r z * G) ≤ ‖z‖ * u r * Mass (Scale B) G := by
    refine (mass_shift (scale_nn hb') (scale_mul B) _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
      (mass_nonneg (scale_nn hb') _)
  have ht := mass_tail hp u
  rw [hz, hm] at ht
  let t := g - monomial d 1
  have he : p - monomial r z * g = p - monomial (r+d) z - monomial r z * t := by
    unfold t
    rw [mul_sub,monomial_mul_monomial,mul_one]
    abel
  have hx : Mass u (p - monomial r z * g) ≤
      Mass u (p - monomial (r+d) z) + ‖z‖ * u r * Mass u t := by
    rw [he]
    exact (mass_sub hu _ _).trans (add_le_add le_rfl (mass_shift hu hm _ _ _))
  refine (add_le_add (mul_le_mul_of_nonneg_left hx ha') hG).trans ?_
  have hh : A * Mass u t + Mass (Scale B) G ≤ A * u d := h
  change _ ≤ A * Mass u p
  rw [← ht]
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (norm_nonneg z) (hu r))]

theorem lower_pivot [LinearOrder σ] {p g : Poly} {d r : σ →₀ ℕ}
    (hp : p ≠ 0) (hg : lex.Monic g) (hd : lex.degree g = d)
    (hr : r + d = lex.degree p)
    (hn : p - monomial r (lex.leadingCoeff p) * g ≠ 0) :
    lex.toSyn (lex.degree (p - monomial r (lex.leadingCoeff p) * g)) <
      lex.toSyn (lex.degree p) := by
  classical
  have hz : lex.leadingCoeff p ≠ 0 := lex.leadingCoeff_ne_zero_iff.mpr hp
  have hm : lex.degree (monomial r (lex.leadingCoeff p) * g) = lex.degree p := by
    rw [degree_mul (monomial_eq_zero.not.mpr hz) hg.ne_zero, degree_monomial, hd]
    simpa [hz] using hr
  refine lt_of_le_of_ne (degree_sub_le.trans (by rw [hm,max_self])) ?_
  intro he
  have hc := lex.coeff_degree_ne_zero_iff.mpr hn
  rw [lex.toSyn.injective he,coeff_sub] at hc
  have he' : (monomial r (lex.leadingCoeff p) * g).coeff (lex.degree p) =
      lex.leadingCoeff p := by
    conv_lhs => arg 2; rw [← hm]
    change lex.leadingCoeff _ = _
    rw [leadingCoeff_mul, leadingCoeff_monomial,hg.leadingCoeff_eq_one,mul_one]
  exact hc (sub_eq_zero.mpr he'.symm)

theorem split_mass (I J : Ideal Poly) (B : ℝ) (hb : 1 ≤ B) :
    ∃ A D : ℝ, 1 ≤ A ∧ B ≤ D ∧ ∀ p ∈ I ⊔ J,
      ∃ q ∈ I, p - q ∈ J ∧ Mass (Scale B) q ≤ A * Mass (Scale D) p := by
  classical
  let : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  obtain ⟨A,w,ha,hw,h⟩ := weighted_table I J B hb
  have hA := hb.trans ha
  have hA' : 0 ≤ A := by linarith
  let u (a : σ →₀ ℕ) := A ^ Finsupp.weight w a
  obtain ⟨m,hm,hm'⟩ := degree_ceiling w
  refine ⟨A,A^m,hA,ha.trans (le_self_pow₀ hA hm.ne'),?_⟩
  have aux : ∀ p ∈ I ⊔ J, ∃ q ∈ I, p-q ∈ J ∧ Mass (Scale B) q ≤ A * Mass u p := by
    intro p
    induction p using (InvImage.wf (fun p : Poly => lex.toSyn (lex.degree p)) lex.wellFoundedLT_syn).induction with
    | h p ih =>
      intro hp
      by_cases hn : p = 0
      · exact ⟨0,I.zero_mem,by simp [hn],by simp [hn]⟩
      obtain ⟨d,g,G,hd,he,hg,hI,hJ,ht⟩ := h p hp hn
      obtain ⟨r,hr⟩ := exists_add_of_le hd
      have hr' : r+d = lex.degree p := by rw [hr,add_comm]
      let z := lex.leadingCoeff p
      let l : Poly := monomial r z
      have hg' : g ∈ I ⊔ J := Submodule.mem_sup.mpr ⟨G,hI,g-G,hJ,by abel⟩
      have hrem : p-l*g ∈ I ⊔ J := (I ⊔ J).sub_mem hp ((I ⊔ J).mul_mem_left _ hg')
      have ex : ∃ q ∈ I, p-l*g-q ∈ J ∧ Mass (Scale B) q ≤ A * Mass u (p-l*g) := by
        by_cases hz : p-l*g = 0
        · exact ⟨0,I.zero_mem,by simp [hz],by simp [hz]⟩
        exact ih _ (lower_pivot hn hg he hr' hz) hrem
      obtain ⟨q,hq,hq',hq''⟩ := ex
      refine ⟨q+l*G,I.add_mem hq (I.mul_mem_left _ hI),?_,?_⟩
      · rw [show p-(q+l*G) = p-l*g-q+l*(g-G) by ring]
        exact J.add_mem hq' (J.mul_mem_left _ hJ)
      refine (mass_add (scale_nn (by linarith)) _ _).trans ((add_le_add hq'' le_rfl).trans ?_)
      exact shift_estimate hb ha hw p g G d r z
        (hr'.symm ▸ lex.degree_mem_support hn) (by rw [hr']; rfl) ht
  intro p hp
  obtain ⟨q,hq,hj,hq'⟩ := aux p hp
  refine ⟨q,hq,hj,hq'.trans (mul_le_mul_of_nonneg_left (mass_mono p ?_) hA')⟩
  intro a _
  dsimp only [u]
  rw [← pow_mul]
  exact pow_le_pow_right₀ hA (hm' a)

end SymmetricCondition
