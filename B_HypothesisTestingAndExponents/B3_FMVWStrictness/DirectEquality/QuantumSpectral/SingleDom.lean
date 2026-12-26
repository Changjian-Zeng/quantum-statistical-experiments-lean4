import QuantumSpectral.StripEntries
import QuantumSpectral.UniformMoment
import QuantumSpectral.GroupsEndpoint
import QuantumSpectral.TensorMomentNorm

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

theorem root_hull (pb : B.PosSemidef) (pd : M.PosSemidef)
    (ht : (matPosRpow M p).trace.re ≤ 1) (hi : h ∈ Ioo (0:ℝ) 1) :
    stripRoot B M p (h:ℂ) ∈ hull (gramSet (flatStates d ∪ {B})) := by
  rw [single_gram_balls pb]
  intro f hf a bound
  exact (strip_poly pb pd p hf).bound hi
    (fun z hz => bound _ (Or.inl (stripRoot_left pb pd ht hz)))
    (fun z hz => bound _ (Or.inr (stripRoot_right pb pd p hz)))

theorem root_dom (pb : B.PosSemidef) (pd : M.PosSemidef)
    (hi : h ∈ Ioo (0:ℝ) 1) (ht : (matPosRpow M (1 / (1-h))).trace.re ≤ 1) :
    matPosRpow B (h/2) * M * matPosRpow B (h/2) ∈ bareRegion (flatStates d ∪ {B}) := by
  have k := (single_gram_iff pb _).mp (root_hull pb pd ht hi)
  rwa [stripRoot_real pb pd hi.1 hi.2 rfl] at k

theorem supported_recover (pb : B.PosSemidef) (pm : M.PosSemidef)
    (hs : matPosRpow B 0 * M = M) (h : ℝ) :
    matPosRpow B (h/2) * tilt B M h * matPosRpow B (h/2) = M := by
  have r := congrArg Matrix.conjTranspose hs
  rw [Matrix.conjTranspose_mul,pm.isHermitian.eq,(isPSD_matPosRpow pb.isHermitian _).1.eq] at r
  unfold tilt
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,matPosRpow_mul_matPosRpow pb.isHermitian,
    show h/2 + -h/2 = 0 by ring,hs,Matrix.mul_assoc,matPosRpow_mul_matPosRpow pb.isHermitian,
    show -h/2 + h/2 = 0 by ring,r]

def innerPower (B M : Space d) : Prop :=
  ∃ h ∈ Ioo (0:ℝ) 1, matPosRpow B 0 * M = M ∧
    (matPosRpow (tilt B M h) (1 / (1-h))).trace.re ≤ 1

theorem single_dom_iff (pb : B.PosSemidef) (pm : M.PosSemidef) :
    M ∈ bareRegion (flatStates d ∪ {B}) ↔
      M.trace.re ≤ 1 ∨ M ≤ B ∨ innerPower B M := by
  constructor
  · intro dom
    by_cases ht : M.trace.re ≤ 1
    · exact Or.inl ht
    by_cases order : M ≤ B
    · exact Or.inr (Or.inl order)
    have off := mt (bare_singleton_iff pb pm).mp order
    obtain ⟨h,hi,e⟩ := inner_moment_weighted pb dom (lt_of_not_ge ht) off
    exact Or.inr (Or.inr ⟨h,hi,single_support_fixed pb dom (lt_of_not_ge ht),e⟩)
  · rintro (small|order|⟨h,hi,hs,le⟩)
    · exact single_flat_member pb pm small
    · exact ⟨pm,fun _ _ hf => ⟨⟨B,Or.inr rfl⟩,hf.order pm pb order⟩⟩
    · have k := root_dom pb (tilt_psd pb pm h) hi le
      rw [supported_recover pb pm hs h] at k
      exact k

end QuantumSpectral
