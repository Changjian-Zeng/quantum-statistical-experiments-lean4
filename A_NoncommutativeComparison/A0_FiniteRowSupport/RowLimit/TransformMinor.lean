import TransformParts

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}

variable [Fintype T] {f : Table T → ℝ} (hx : shared X)

include hx

theorem score_power (hf : Normalized X f) (A : System X) (n : ℕ) :
    score f (A^n) = n * score f A := by
  induction n with
  | zero => rw [pow_zero,score_one hf hx,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,score_prod hf hx,ih]
    push_cast
    ring

theorem score_half (hf : Normalized X f) {A B : System X}
    (h : totalMass A = totalMass B) :
    score f (A+B) = f (blend (1/2) (rep A) (rep B)).val := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hq : (1/2:ℝ) < 1 := by norm_num
  have e := score_flag hf hx h hp hq
  have z : state (weight X (1-1/2) (sub_pos.mpr hq)) = state (weight X (1/2) hp) :=
    relabel_eq (Equiv.refl Unit) fun t i => by change (1:ℝ)-1/2=1/2; norm_num
  rw [z,← mul_add,score_prod hf hx,score_weight hf hx,
    zero_add] at e
  exact e

theorem peak_sum (hf : Stable X f) (hp : PeakRule X f) {A B : System X}
    (h : totalMass A = totalMass B) :
    score f (A+B) = max (score f A) (score f B) := by
  rw [score_half hx hf.toNormalized h]
  exact hp _ ⟨by norm_num,by norm_num⟩ _ _

theorem peak_large (hf : Stable X f) (hp : PeakRule X f) (A B : System X) :
    ∃ n : ℕ, score f (A+B) <
      score f (A*(record (⟨X,domain_origin hx⟩ : Laws X))^n+B) := by
  let U := record (⟨X,domain_origin hx⟩ : Laws X)
  have h := hf.toNormalized
  have hu : score f U = 1 := (score_record h _).trans hf.unit
  obtain ⟨L,R,p,pp,hl,hr⟩ := split_parts A B
  obtain ⟨n,hn⟩ := exists_nat_gt (score f (A+B) + score f (L+R))
  have e (n : ℕ) : totalMass (U^n) = 1 := by
    induction n with
    | zero => rw [pow_zero,total_one]
    | succ n ih => rw [pow_succ,total_prod,ih,one_mul,total_lift]
  have h1 : totalMass (A*L*U^n) = fun _ => p := by rw [total_prod,e,mul_one,hl]
  have h2 : totalMass (A*R*U^n+B*(L+R)) = fun _ => 1-p := by
    rw [total_sum,total_prod,e,mul_one,← total_sum,hr]
  have hs := sum_record pp h1 h2
  rw [show A*L*U^n + (A*R*U^n+B*(L+R)) = (A*U^n+B)*(L+R) by
    simp only [add_mul,mul_add]; ac_rfl] at hs
  have k : score f (A*U^n+B) + score f (L+R) =
      max (score f (A*R*U^n+B*(L+R))) (score f (A*L*U^n)) := by
    rw [← score_prod h hx,hs,score_record h]
    exact hp p pp _ _
  have u := le_max_right (score f (A*R*U^n+B*(L+R))) (score f (A*L*U^n))
  rw [← k,score_prod h hx,score_power hx h,hu,mul_one] at u
  have v : 0 ≤ score f (A*L) := h.pos _ (rep _).property
  refine ⟨n,?_⟩
  change score f (A+B) < score f (A*U^n+B)
  linarith

end RowTransform

#print axioms RowTransform.score_power
#print axioms RowTransform.score_half
#print axioms RowTransform.peak_sum
#print axioms RowTransform.peak_large
