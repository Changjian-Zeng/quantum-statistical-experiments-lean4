import PowerScore

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1650000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V S T G H : Matrix O O ℂ} {s P : ℝ} {χ : ℝ → ℝ}

structure Normal (χ : ℝ → ℝ) : Prop where
  positive : ∀ x : ℝ, 0 < x → x ≤ 1 → 0 ≤ χ x
  unit : χ 1 = 1

/-- Uniform lower bound for the single starting qubit experiment.
Only starts with strictly positive denominator are tested. -/
def Bound (X Y : Matrix I I ℂ) (S T G H : Matrix O O ℂ) (χ : ℝ → ℝ) (s P : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] (x y : Bool → ℂ) (u v : R → Bool → ℂ)
    (K : R → Matrix (Bool × O) (I × Bool) ℂ),
    rayInner x x = 1 → rayInner y y = 1 → rayInner x y ≠ 0 →
    ‖rayInner x y‖ ≤ 1 → 0 < χ ‖rayInner x y‖ →
    (∀ r, rayInner (u r) (u r) = 1) → (∀ r, rayInner (v r) (v r) = 1) →
    (∀ r, rayInner (u r) (v r) ≠ 0) → (∀ r, ‖rayInner (u r) (v r)‖ ≤ 1) →
    ∑ r, (K r)ᴴ * K r = 1 →
    (∀ r, lands S (u r) (branch X x (K r))) →
    (∀ r, lands T (v r) (branch Y y (K r))) →
    χ ‖rayInner x y‖ * P ≤ ∑ r, χ ‖rayInner (u r) (v r)‖ *
      score s (value G (u r) (branch X x (K r))) (value H (v r) (branch Y y (K r)))

omit [DecidableEq O] in
theorem expand_face (e : U ≤ S) {u : Bool → ℂ} {A : Matrix (Bool × O) (Bool × O) ℂ}
    (h : lands U u A) : lands S u A := by
  obtain ⟨B,c,p,q,b,t⟩ := h
  exact ⟨B,c,p,q,b.trans (smul_le_smul_of_nonneg_left e q.le),t⟩

theorem trial_bound (t : Table X Y U V) (peak : Peak t) (n : Normal χ)
    (g : G.PosSemidef) (h : H.PosSemidef) (p : 0 ≤ s) (q : s < 1)
    (a : U ≤ S) (b : V ≤ T) (bound : Bound X Y S T G H χ s P) :
    P ≤ (G*U).trace.re + (H*V).trace.re := by
  let w := fun j => χ ‖rayInner (t.u j) (t.v j)‖
  have wp (j : t.J) : 0 ≤ w j :=
    n.positive _ (norm_pos_iff.mpr (t.nz j)) (peak.1 j)
  let x := fun j k r => value G (t.u k) (branch X (t.u j) (t.K j k r))
  let y := fun j k r => value H (t.v k) (branch Y (t.v j) (t.K j k r))
  have xp (j k : t.J) (r : t.R) : 0 ≤ x j k r :=
    value_pos g ((t.left.pos j).mul_mul_conjTranspose_same (t.K j k r))
  have yp (j k : t.J) (r : t.R) : 0 ≤ y j k r :=
    value_pos h ((t.right.pos j).mul_mul_conjTranspose_same (t.K j k r))
  have one (j : t.J) :
      w j * P ≤
      (∑ k, ∑ r, w k * (exp (s*t.move j k r) * x j k r)) +
      (∑ k, ∑ r, w k * (exp ((s-1)*t.move j k r) * y j k r)) := by
    rcases (wp j).eq_or_lt with e|e
    · rw [← e,zero_mul]
      exact add_nonneg
        (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun r _ =>
          mul_nonneg (wp k) (mul_nonneg (exp_pos _).le (xp j k r)))
        (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun r _ =>
          mul_nonneg (wp k) (mul_nonneg (exp_pos _).le (yp j k r)))
    have l := bound (t.J × t.R) (t.u j) (t.v j) (fun z => t.u z.1) (fun z => t.v z.1)
      (fun z => t.K j z.1 z.2) (t.unitL j) (t.unitR j) (t.nz j) (peak.1 j) e
      (fun z => t.unitL z.1) (fun z => t.unitR z.1) (fun z => t.nz z.1)
      (fun z => peak.1 z.1) (by rw [Fintype.sum_prod_type]; exact t.left.tp j)
      (fun z => expand_face a (row_lands t.left t.ha t.unitL j z.1 z.2))
      (fun z => expand_face b (row_lands t.right t.hb t.unitR j z.1 z.2))
    rw [Fintype.sum_prod_type] at l
    apply l.trans
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (score_le p q (xp j k r) (yp j k r) _) (wp k)
  let μ := ∑ j, t.weight s j*w j
  have mp : 0 < μ := by
    obtain ⟨k,hk⟩ := peak.2
    have e : w k = 1 := (congrArg χ hk).trans n.unit
    exact lt_of_lt_of_le (mul_pos (t.weight_pos s k) (show 0 < w k from e.symm ▸ zero_lt_one))
      (Finset.single_le_sum (fun j _ => mul_nonneg (t.weight_pos s j).le (wp j))
        (Finset.mem_univ k))
  apply (mul_le_mul_iff_right₀ mp).mp
  have l := weighted (t.left_fit s) t.unitL w G
  have r := weighted (t.right_fit s) t.unitR w H
  unfold μ
  rw [mul_add,← l,← r,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by
    rw [mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (one j) (t.weight_pos s j).le

end FlagPowers
