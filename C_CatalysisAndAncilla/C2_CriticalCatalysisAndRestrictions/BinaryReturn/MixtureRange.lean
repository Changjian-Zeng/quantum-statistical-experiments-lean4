import MixtureCorrection

noncomputable section
namespace FlagMixture
open Matrix QuantumFlags FlagSlopes FlagCompletion
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1450000

variable {O L : Type} [Fintype O] [DecidableEq O] [Fintype L] [DecidableEq L]
  {U V : Matrix O O ℂ}

theorem spectral_range (hu : U.PosSemidef) (t : U.trace ≠ 0) :
    ∃ (S : Finset O) (W : Matrix O S ℂ) (m : ℝ), S.Nonempty ∧ 0 < m ∧ Wᴴ * W = 1 ∧
      m • (1 : Matrix S S ℂ) ≤ Wᴴ * U * W ∧ rest W * U = 0 := by
  let F : Matrix O O ℂ := hu.isHermitian.eigenvectorUnitary
  let d := hu.isHermitian.eigenvalues
  let D := diagonal fun i => (d i : ℂ)
  have unit : Fᴴ * F = 1 := Unitary.star_mul_self_of_mem hu.isHermitian.eigenvectorUnitary.2
  have spec : U = F * D * Fᴴ := by
    have a := hu.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at a
    exact a
  let S := Finset.univ.filter fun i => 0 < d i
  have z (i : O) (hi : i ∉ S) : d i = 0 :=
    (le_of_not_gt fun a => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)).antisymm
      (hu.eigenvalues_nonneg i)
  have ne : S.Nonempty := by
    by_contra h
    apply t
    rw [hu.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_eq_zero fun i _ => Complex.ofReal_eq_zero.mpr (z i (fun e => h ⟨i,e⟩))
  let C : Matrix O S ℂ := Matrix.of fun i j => if i = j.val then 1 else 0
  have iso : Cᴴ * C = 1 := by
    ext i j
    simp [C,Matrix.mul_apply,Matrix.one_apply,apply_ite star,eq_comm]
  have support : C * Cᴴ * D = D := by
    ext i j
    rw [show D = diagonal (fun k => (d k : ℂ)) from rfl,Matrix.mul_diagonal,Matrix.mul_apply]
    by_cases hj : j ∈ S
    · let l : S := ⟨j,hj⟩
      rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _) (by
        intro a _ e
        have k : j ≠ a.val := fun b => e (Subtype.ext b.symm)
        simp [C,k])]
      by_cases e : i = j <;> simp [C,l,e]
    by_cases e : i = j <;> simp [z j hj,e]
  obtain ⟨r,hr,lo⟩ := Finset.exists_min_image S d ne
  refine ⟨S,F*C,d r,ne,(Finset.mem_filter.mp hr).2,?_,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ,unit,Matrix.one_mul,iso]
  · have e : (F*C)ᴴ * U * (F*C) = diagonal (fun i : S => (d i : ℂ)) := by
      rw [spec,conjTranspose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Fᴴ F,← Matrix.mul_assoc Fᴴ F,unit,Matrix.one_mul,Matrix.one_mul]
      ext i j
      by_cases e : i = j <;>
        simp [C,D,Matrix.mul_apply,diagonal_apply,apply_ite star,ite_mul,mul_ite,e,Ne.symm]
    rw [e,← sub_nonneg,show diagonal (fun i : S => (d i : ℂ)) -
      d r • (1 : Matrix S S ℂ) = diagonal (fun i : S => ((d i - d r : ℝ) : ℂ)) from by
      ext i j
      by_cases h : i = j <;> simp [h,Complex.real_smul]]
    exact (posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast sub_nonneg.mpr (lo i i.property)).nonneg
  rw [rest,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,spec,conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Fᴴ F,unit,Matrix.one_mul,← Matrix.mul_assoc Cᴴ D,
    ← Matrix.mul_assoc C (Cᴴ * D),← Matrix.mul_assoc C Cᴴ,support]

omit [DecidableEq L] in
theorem restrict_pair (hu : U.PosSemidef) (hv : V.PosSemidef)
    (W : Matrix O L ℂ) (cut : rest W * (U+V) = 0) :
    U = W * (Wᴴ * U * W) * Wᴴ := by
  have k : rest W * U * (rest W)ᴴ = 0 := by
    have h := congrArg (fun M => M * (rest W)ᴴ) cut
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.zero_mul] at h
    exact le_antisymm (by
      rw [← h]
      exact le_add_of_nonneg_right (hv.mul_mul_conjTranspose_same _).nonneg)
      (hu.mul_mul_conjTranspose_same _).nonneg
  have t := erase hu (rest W) k
  rw [rest,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at t
  have r := congrArg Matrix.conjTranspose t
  rw [conjTranspose_mul,conjTranspose_mul,hu.isHermitian.eq,conjTranspose_conjTranspose] at r
  rw [← Matrix.mul_assoc W (Wᴴ * U),← Matrix.mul_assoc W Wᴴ,← t,Matrix.mul_assoc,← r]

end FlagMixture
