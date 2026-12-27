import ScProbe
import ScAgree
import ScSubspaces

namespace SymmetricCondition
open Finset Matrix WithLp
open scoped Matrix.Norms.L2Operator NNReal
variable {I T : Type} [Fintype I] [DecidableEq I]

theorem absorb_factor {A D d k b : ℝ} (hd : 0 ≤ D) (hdim : 0 ≤ d)
    (hb : 0 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    d ^ n * (A * (k * (d ^ n * (b * D ^ n)))) ≤
      (max 1 (A*k) * (d*d*D))^n * b := by
  have h : A*k ≤ (max 1 (A*k))^n :=
    (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by positivity)) hb)
  simp only [mul_pow]
  exact le_of_eq (by ring)

theorem fixed_group (P : T → Matrix I I ℂ) (hp : ∀ i, (P i)ᴴ = P i)
    (hi : ∀ i, P i * P i = P i) (s : Finset T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ E : Matrix (Fin n → I) (Fin n → I) ℂ, Eᴴ = E → E * E = E →
    LinearMap.range E.mulVecLin = (⨆ i ∈ s, LinearMap.range (Tens n (P i)).mulVecLin) →
    ∀ (H : Type) [Fintype H] (K : Matrix H (Fin n → I) ℂ) (b : ℝ), 0 ≤ b →
    (∀ i ∈ s, ‖K * Tens n (P i)‖ ≤ b) → ‖K * E‖ ≤ C^n * b := by
  obtain ⟨A,D,hA,hD,hext⟩ := joint_extension (fun i => LeftAct (P i))
    (fun i => act_idem (hi i)) s
  let d : ℝ := Fintype.card I
  let C := max 1 (A*s.card) * (d*d*D)
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro n hn E hE hiE hr H _ K b hb hK
  obtain ⟨F,hF,hiF,hFr,hspan⟩ := orthogonal_span P hp hi s n
  have hh := projection_unique hE hiE hF hiF (hr.trans hFr.symm)
  subst F
  have hA' : 0 ≤ A := by linarith
  have hD' : 0 ≤ D := by linarith
  have hd : 0 ≤ d := by unfold d; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  let B := d ^ n * (b * D ^ n)
  have hB : 0 ≤ B := by unfold B; positivity
  have hcol : ∀ y : H → ℂ, ‖toLp 2 y‖ ≤ 1 → ∀ c : Fin n → I,
      ‖∑ r, star (y r) * (K * E) r c‖ ≤ A * (s.card * B) := by
    intro y hy c
    let a (x : Fin n → I) := ∑ r, star (y r) * K r x
    obtain ⟨q,hq,hm⟩ := hext (TestPoly a c)
    rw [← dual_action]
    refine (ray_span_le P s n E hspan (projection_entry_le hE hiE) a c q hq).trans
      (hm.trans (mul_le_mul_of_nonneg_left ?_ hA'))
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul s _ B fun i h => restricted_mass (P i) K y hy c hD' (hK i h)
  refine (norm_of_dual _ (by positivity) hcol).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact (absorb_factor (A := A) (k := s.card) hD' hd hb hn).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc (le_max_right _ _) _) hb)

end SymmetricCondition
