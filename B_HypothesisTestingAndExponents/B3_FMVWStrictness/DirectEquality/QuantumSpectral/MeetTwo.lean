import QuantumSpectral.MeetJoint
import QuantumSpectral.MeetStability

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

def shortTilt (δ : ℝ) := shortDiag (1 - Real.exp (-δ)/2) (Real.exp (-δ)/2)

theorem short_diagonal (a : ℝ) :
    a • shortRho = shortDiag (a/2) (a/2) := by
  rw [shortRho,shortJ_diag,shortDiag_smul,shortDiag_smul,mul_one,← mul_div_assoc,mul_one]

theorem short_tilt_properties {δ : ℝ} (h : 0 < δ) :
    shortTilt δ ∈ flatStates 4 ∧ shortTilt δ ≠ shortRho ∧
    supportProj (shortTilt δ) = shortJ ∧ supportProj shortRho = shortJ ∧
    Real.exp (-δ) • shortRho ≤ shortTilt δ ∧ Real.exp (-δ) • shortRho ≤ shortRho := by
  have l := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  have a : 0 < 1 - Real.exp (-δ)/2 := by linarith
  have b : 0 < Real.exp (-δ)/2 := by positivity
  have v : shortRho = shortDiag (1/2) (1/2) := by simpa using short_diagonal 1
  have sub (x y : ℝ) : shortDiag x y - Real.exp (-δ) • shortRho =
      shortDiag (x - Real.exp (-δ)/2) (y - Real.exp (-δ)/2) := by
    rw [short_diagonal,shortDiag,shortDiag,shortDiag,diagonal_sub]
    congr 1
    funext i
    fin_cases i <;> simp
  unfold shortTilt
  refine ⟨⟨shortDiag_psd a.le b.le,?_⟩,?_,?_,?_,?_,?_⟩
  · simp [shortDiag,Matrix.trace,Fin.sum_univ_succ]
  · intro eq
    have e := congrArg (fun M : Space 4 => (M 1 1).re) eq
    rw [v] at e
    change ((Real.exp (-δ)/2 : ℝ) : ℂ).re = ((1/2 : ℝ) : ℂ).re at e
    rw [Complex.ofReal_re,Complex.ofReal_re] at e
    linarith
  · rw [supportProj,shortDiag_power a b,Real.rpow_zero,Real.rpow_zero,shortJ_diag]
  · rw [v,supportProj,shortDiag_power (by norm_num) (by norm_num),Real.rpow_zero,shortJ_diag]
  · rw [Matrix.le_iff,sub]
    exact shortDiag_psd (by linarith) (by linarith)
  · rw [Matrix.le_iff]
    nth_rw 1 [v]
    rw [sub]
    exact shortDiag_psd (by linarith) (by linarith)

theorem short_two {r : ℝ} (hr : r ∈ Ioo shortR0 (shortR0 + 3/10*Real.log 2)) :
    ∃ Y ∈ flatStates 4, Y ≠ shortRho ∧ supportProj Y = shortJ ∧
      supportProj shortRho = shortJ ∧
      sSup (familyValues openValues {shortRho,Y} {shortP,shortQ} r) + (shortNew r-shortOld r)/2 ≤
        sInf (strictCosts {shortRho,Y} {shortP,shortQ} r) ∧
      sSup (familyValues openValues {shortRho,Y} {shortP,shortQ} r) <
        sInf (strictCosts {shortRho,Y} {shortP,shortQ} r) := by
  let δ := (shortNew r - shortOld r)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr ((short_exact_gap r).mpr hr))
  obtain ⟨p,n,b,c,d,e⟩ := short_tilt_properties hd
  refine ⟨_,p,n,b,c,?_⟩
  have i : shortRho ∈ ({shortRho,shortTilt δ} : Set (Space 4)) := by simp
  have s : StateFamily {shortRho,shortTilt δ} := by
    refine ⟨⟨_,i⟩,?_⟩
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro _ (rfl|rfl)
    · exact shortRho_flat
    exact p
  have h := dominated_family (δ := δ) s ((finite_singleton _).insert _).isCompact i
    short_states ((finite_singleton _).insert _).isCompact (by
      simp only [mem_insert_iff,mem_singleton_iff]
      rintro _ (rfl|rfl)
      · exact e
      exact d) r
  change _ ≤ shortOld r + δ ∧ shortNew r ≤ _ at h
  dsimp [δ] at h hd
  constructor <;> linarith [h.1,h.2]

end QuantumSpectral
