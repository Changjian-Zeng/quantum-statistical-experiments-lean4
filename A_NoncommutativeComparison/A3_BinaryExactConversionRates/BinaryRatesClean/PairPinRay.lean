import PairPinSupply
import ReadOrder

noncomputable section
namespace PinnedRates.Faithful
open JointGrid (Packet)
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1900000

variable {I : Type} [Fintype I] {A B : Sq I}

def rayRead (A : Sq I) (u : I → ℂ) : ℝ := (star u ⬝ᵥ A *ᵥ u).re

theorem ray_continuous (A : Sq I) : Continuous (rayRead A) := by
  unfold rayRead dotProduct
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply]
  fun_prop

theorem ray_smul (A : Sq I) (u : I → ℂ) (r : ℝ) :
    rayRead A (r • u) = r * (r * rayRead A u) := by
  simp only [rayRead,star_smul,star_trivial,Matrix.mulVec_smul,smul_dotProduct,
    dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]

theorem ray_top [Nonempty I] (ha : A.PosDef) (hb : B.PosDef) :
    ∃ c : ℝ, A ≤ c • B ∧ ∃ u : I → ℂ, u ≠ 0 ∧ rayRead A u = c * rayRead B u := by
  let S := Metric.sphere (0:I → ℂ) 1
  have sn : S.Nonempty := by
    refine ⟨(1:I → ℂ),?_⟩
    simp [S]
  have snz (u : I → ℂ) (hu : u ∈ S) : u ≠ 0 := by
    rintro rfl
    simp [S] at hu
  have bp (u : I → ℂ) (hu : u ∈ S) : 0 < rayRead B u :=
    (Complex.pos_iff.mp (hb.dotProduct_mulVec_pos (snz u hu))).1
  have cont : ContinuousOn (fun u => rayRead A u / rayRead B u) S :=
    (ray_continuous A).continuousOn.div (ray_continuous B).continuousOn
      (fun u hu => (bp u hu).ne')
  obtain ⟨u,hu,mx⟩ := (isCompact_sphere _ _).exists_isMaxOn sn cont
  let c := rayRead A u / rayRead B u
  refine ⟨c,?_,u,snz u hu,(div_mul_cancel₀ _ (bp u hu).ne').symm⟩
  apply RegularBridge.read_le ha.posSemidef.isHermitian (hb.posSemidef.isHermitian.smul (show IsSelfAdjoint c from star_trivial c))
  intro x
  rw [smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]
  change rayRead A x ≤ c * rayRead B x
  by_cases hx : x = 0
  · simp [hx,rayRead]
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ S := by
    rw [show S = Metric.sphere (0:I → ℂ) 1 from rfl,Metric.mem_sphere,dist_zero_right]
    rw [show y = ‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have h : rayRead A y ≤ c * rayRead B y := (div_le_iff₀ (bp y hy)).mp (mx hy)
  have eq : ‖x‖ • y = x := smul_inv_smul₀ hp.ne' x
  calc
    _ = rayRead A (‖x‖ • y) := congrArg (rayRead A) eq.symm
    _ ≤ c * rayRead B (‖x‖ • y) := by
      rw [ray_smul A y,ray_smul B y,mul_left_comm c,mul_left_comm c]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hp.le) hp.le
    _ = _ := by rw [eq]

theorem ray_project (h : A.PosDef) (x : I → ℂ) :
    (vecProj x * A).trace = (rayRead A x : ℂ) := by
  rw [trace_mul_comm,vecProj,Matrix.mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact Complex.ext rfl (h.posSemidef.isHermitian.im_star_dotProduct_mulVec_self x)

theorem point_read [Nonempty I] [DecidableEq I] (ha : A.PosDef) (hb : B.PosDef)
    (sa : IsQuantumState A) (sb : IsQuantumState B) (ne : A ≠ B) :
    ∃ c : ℝ, 1 < c ∧ A ≤ c • B ∧ ∃ E : Sq I, E.PosSemidef ∧
      (E*A).trace = (c:ℂ) ∧ (E*B).trace = 1 := by
  obtain ⟨c,le,x,hx,e⟩ := ray_top ha hb
  have h : 1 < c := by
    by_contra! f
    have b := le.trans (smul_le_smul_of_nonneg_right f hb.posSemidef.nonneg)
    rw [one_smul] at b
    exact ne (binFlag_equal sa sb ((loewnerLE_iff_le _ _).mpr b))
  have bp : 0 < rayRead B x := (Complex.pos_iff.mp (hb.dotProduct_mulVec_pos hx)).1
  refine ⟨c,h,le,(rayRead B x)⁻¹ • vecProj x,
    (vecProj_posSemidef x).smul (inv_nonneg.mpr bp.le),?_,?_⟩
  · rw [Matrix.smul_mul,trace_smul,ray_project ha,e,Complex.real_smul,
      ← Complex.ofReal_mul, mul_left_comm,inv_mul_cancel₀ bp.ne',mul_one]
  · rw [Matrix.smul_mul,trace_smul,ray_project hb,Complex.real_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ bp.ne',Complex.ofReal_one]

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.rayRead
#print axioms PinnedRates.Faithful.ray_continuous
#print axioms PinnedRates.Faithful.ray_smul
#print axioms PinnedRates.Faithful.ray_top
#print axioms PinnedRates.Faithful.ray_project
#print axioms PinnedRates.Faithful.point_read