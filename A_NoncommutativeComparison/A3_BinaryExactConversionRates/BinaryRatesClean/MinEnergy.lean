import EnergyFloor
import EnergyLaw
import LabelSpace
import CrossMatrix

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 
variable (k : PhaseLabel L) (W : Packet L)

def low (k : PhaseLabel L) (W : Packet L) (x : W.D → ℂ) : ℝ :=
  sInf {a | ∃ P, vecAt P 0 = x ∧ labelEnergy W 0 k.pick P = a}

theorem low_glb (x : W.D → ℂ) :
    IsGLB {a | ∃ P, vecAt P 0 = x ∧ labelEnergy W 0 k.pick P = a} (low k W x) := by
  apply isGLB_csInf
  · exact ⟨_,fun i => Polynomial.C (x i), by ext; simp [vecAt],rfl⟩
  · refine ⟨0,?_⟩
    rintro _ ⟨P,_,rfl⟩
    exact energy_nonneg W k.pick k.meas P

theorem low_le (P : W.D → Polynomial ℂ) :
    low k W (vecAt P 0) ≤ labelEnergy W 0 k.pick P :=
  (low_glb k W _).1 ⟨P,rfl,rfl⟩

theorem low_pos (x : W.D → ℂ) (h : x ≠ 0) : 0 < low k W x := by
  obtain ⟨b,p,t⟩ := energy_floor W k.pick k.meas x h
  exact p.trans_le ((low_glb k W x).2 (by rintro _ ⟨P,e,rfl⟩; exact t P e))

theorem low_nn (x : W.D → ℂ) : 0 ≤ low k W x := by
  apply (low_glb k W x).2
  rintro _ ⟨P,_,rfl⟩
  exact energy_nonneg W k.pick k.meas P

theorem low_approx (x : W.D → ℂ) {ε : ℝ} (e : 0 < ε) :
    ∃ P, vecAt P 0 = x ∧ labelEnergy W 0 k.pick P < low k W x + ε := by
  obtain ⟨_,⟨P,t,rfl⟩,_,a⟩ := (low_glb k W x).exists_between (lt_add_of_pos_right _ e)
  exact ⟨P,t,a⟩

theorem low_mul_le (r : ℂ) (x : W.D → ℂ) :
    low k W (r • x) ≤ ‖r‖ ^ 2 * low k W x := by
  by_cases h : r = 0
  · subst r
    let P := fun i => Polynomial.C (x i)
    have e := low_le k W ((0:ℂ) • P)
    rw [vec_smul,energy_smul W k.pick k.meas] at e
    simpa using e
  rw [← div_le_iff₀' (by positivity : 0 < ‖r‖ ^ 2)]
  apply (low_glb k W x).2
  rintro _ ⟨P,rfl,rfl⟩
  rw [div_le_iff₀' (by positivity : 0 < ‖r‖ ^ 2), ← energy_smul W k.pick k.meas,← vec_smul]
  exact low_le k W _

theorem low_mul (r : ℂ) (x : W.D → ℂ) : low k W (r • x) = ‖r‖ ^ 2 * low k W x := by
  refine (low_mul_le k W r x).antisymm ?_
  by_cases h : r = 0
  · simpa [h] using low_nn k W 0
  have a := low_mul_le k W r⁻¹ (r • x)
  rw [inv_smul_smul₀ h,norm_inv,inv_pow,← div_eq_inv_mul, le_div_iff₀ (by positivity)] at a
  rwa [mul_comm]

end CircleRead
#print axioms CircleRead.low
#print axioms CircleRead.low_glb
#print axioms CircleRead.low_le
#print axioms CircleRead.low_pos
#print axioms CircleRead.low_nn
#print axioms CircleRead.low_approx
#print axioms CircleRead.low_mul_le
#print axioms CircleRead.low_mul
