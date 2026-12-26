import AxisVariation
import AxisRoot
import AxisOrder
import SphereSection

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

open MeasureTheory Filter Topology
variable [Fintype D] [DecidableEq D] {μ : Measure (D → ℂ)} {x : D → ℂ}
variable {B : (D → ℂ) → ℝ} {m : ℕ}

theorem variation_peak (s : SphereLaw μ) (u : star x ⬝ᵥ x = 1)
    {M : ℝ} (b : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z ∧ B z ≤ M)
    (v : ∀ m, 0 < m → Variation μ B x m)
    (limit : ∀ m : ℕ, 0 < m → Tendsto (fun t => ∫ z, axialTest x B m z *
       density (axial x t) z ∂μ) atTop (𝓝 ((B x ^ m)⁻¹))) :
    lengthPeak μ B x := by
  have : Nonempty D := unit_space u
  intro m p
  obtain ⟨β,C,d,e,h,hd,he,hv,data,up⟩ := v m p
  have curv (t : ℝ) (ht : t ∈ Set.Ioi (0:ℝ)) : C t * e t ≤ d t ^ 2 := by
    obtain ⟨V,R,U,q,l,i⟩ := hv t ht
    exact variation_scalar (h _ (Set.mem_Ici.mpr (le_of_lt ht))) q l i
  let r := sizeAt D m * M^m
  have lo (t : ℝ) (a : 0 ≤ t) : 1 ≤ r * (exp (β*t) * C t) := by
    obtain ⟨j,sj,ej,fi,eq⟩ := data t a
    rw [← eq]
    unfold r
    rw [mul_assoc]
    exact cost_floor s (axial_pos u t) (axial_lower u a) (axial_quad u t) p b sj ej fi
  have rp : 0 < r := pos_of_mul_pos_left (zero_lt_one.trans_le (lo 0 le_rfl))
    (mul_nonneg (exp_pos _).le (h 0 (Set.mem_Ici.mpr le_rfl)).le)
  have l (t : ℝ) (ht : 0 ≤ t) : 1/r ≤ exp (β*t) * C t := by
    rw [div_le_iff₀ rp, mul_comm]
    exact lo t ht
  have val := curve_bound h hd he curv (one_div_pos.mpr rp) l up (limit m p)
  obtain ⟨j,sj,ej,fi,eq⟩ := data 0 le_rfl
  have a : valueAt B m j (axial x 0) =ᵐ[μ] fun z => amplitude z m j / B z ^ m := by
    filter_upwards [s.unit] with z hz
    rw [valueAt,origin_density _ hz,mul_one]
  rw [mul_zero,exp_zero,one_mul] at eq
  exact ⟨j,sj,ej,fi.congr a,(integral_congr_ae a).symm.trans_le (eq.trans_le val)⟩

end CircleLimits
#print axioms CircleLimits.variation_peak
