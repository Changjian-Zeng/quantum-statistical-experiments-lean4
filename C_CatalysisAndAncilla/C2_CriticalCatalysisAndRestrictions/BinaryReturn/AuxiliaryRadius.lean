import RadiusTilt
import RadiusReturn
import RadiusThreshold

noncomputable section
namespace AuxiliaryRadius
open Real QuantumCommon Matrix Filter FlagCriteria FlagCriteria.Radius
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1500000

def tilt (r : ℝ) (n : ℕ) := (nearest (r*sqrt (n:ℝ)):ℝ)/2

def weights (r : ℝ) (n : ℕ) (i : Fin 2) := bias (if i=0 then tilt r n else -tilt r n)

theorem rows (r : ℝ) (n : ℕ) : positiveRows (weights r n) := by
  refine ⟨by decide,fun _ _ => bias_pos _ _,fun i => ?_⟩
  simp only [weights,Fin.sum_univ_two,bias,ite_true,one_ne_zero,ite_false,← add_div]
  exact div_self (by positivity)

theorem reading (r : ℝ) (n : ℕ) :
    information (classicalRegister (weights r n)) = loss (tilt r n) := by
  simp only [information,classicalRegister,weights,ite_true,one_ne_zero,ite_false]
  rfl

theorem rounded_reading {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    |information (classicalRegister (weights r n)) - r*sqrt (n:ℝ)/2| ≤ log 2 + 1/4 := by
  have nonneg : 0 ≤ r*sqrt (n:ℝ) := by positivity
  have h : 0 ≤ tilt r n := by
    rw [tilt,nearest,ite_eq_right nonneg.not_gt]
    have g := Int.floor_nonneg.mpr (show 0 ≤ r*sqrt (n:ℝ)+1/2 by positivity)
    positivity
  rw [reading,abs_le]
  have g := loss_bounds h
  have e := abs_le.mp (nearest_error (r*sqrt (n:ℝ)))
  unfold tilt at g ⊢
  constructor <;> linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (X : Fin 2 → Matrix I I ℂ) (Y : Fin 2 → Matrix O O ℂ) (d : ℕ)

def Comparison (u v r B : ℝ) :=
  ∀ x, curve u (x-r)+curve u (x-(-r)) < exp B * (curve v (x-r)+curve v (x-(-r)))

def Implemented (u v B : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r^2 ≤ u*v/(u+v) → Comparison u v r B → ∀ᶠ n : ℕ in atTop,
    fixedBlocks X Y (classicalRegister (weights r n)) n (n-d)

variable {u v J A B : ℝ}
theorem two_letters (hu : 0 < u) (hv : u < v) (ha : 0 ≤ A)
    (size : A^2 < u*v/(u+v)) (h : exponent u v A = B)
    (ok : Implemented X Y d u v B) : classicalUpper X Y d A := by
  intro b hb
  obtain ⟨r,l,s,t,_,cmp⟩ := strict_pair hu hv ha size h b hb
  have rp := ha.trans_lt l
  have top : Tendsto (fun n : ℕ => sqrt (n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨2,?_⟩
  filter_upwards [ok r rp t cmp,top.eventually (eventually_gt_atTop ((log 2+1/4)/(b-r/2)))]
    with n hK hn
  refine ⟨2,le_rfl,weights r n,rows r n,hK,?_⟩
  rw [← classical_information (rows r n)]
  linarith only [(div_lt_iff₀ (sub_pos.mpr s)).mp hn,(abs_le.mp (rounded_reading rp.le n)).2]

theorem one_gain_return (hu : 0 < u) (hv : u < v) (hj : 0 < J) (hs : J ≤ 1/10)
    (k : ℕ) (hk : 2 ≤ k) (level : log (sqrt (v/u)) = J*((k:ℝ)-1/2))
    (ok : Implemented X Y (k-1) u v (((k:ℝ)-1)*J))
    (lo : lowerCuts X Y (k-1) (radius u v J)) :
    IsLeast {r : ℝ | 0 ≤ r ∧ Admits u v r (exp (((k:ℝ)-1)*J))} (radius u v J) ∧
    classicalUpper X Y (k-1) (radius u v J) ∧
    radiusLimit X Y (k-1) (sqrt (J/(1/u-1/v))) := by
  obtain ⟨sz,least⟩ := one_gain hu hv hj hs k hk level
  have h : exponent u v (radius u v J) = ((k:ℝ)-1)*J := by
    have d := sub_pos.mpr (one_div_lt_one_div_of_lt hu hv)
    rw [log_sqrt (div_nonneg (hu.trans hv).le hu.le),log_div (hu.trans hv).ne' hu.ne'] at level
    rw [exponent,radius,sq_sqrt (div_pos hj d).le,mul_div_cancel₀ _ d.ne']
    linarith
  have high := two_letters X Y (k-1) hu hv (sqrt_nonneg _) sz h ok
  exact ⟨least,high,radius_of_cuts X Y (k-1) lo high⟩

end AuxiliaryRadius
