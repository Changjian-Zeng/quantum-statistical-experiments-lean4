import QuantumSpectral.MeetGlobal
import QuantumSpectral.MeetCapSlice
import QuantumSpectral.MeetActual

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open scoped Matrix.Norms.Frobenius

theorem short_upper (r : ℝ) {z : ℝ}
    (k : ∀ t ∈ Icc (0:ℝ) 1, shortCap r t ≤ z) : Real.exp (shortNew r)/2 ≤ z := by
  let t := Real.exp (shortNew r)/2
  let u := Real.sqrt t
  let X := shortDiag u u
  have tt : 0 < t := by unfold t; positivity
  have e : u*u=t := Real.mul_self_sqrt tt.le
  have he : X*Xᴴ=Real.exp (shortNew r) • shortRho := by
    rw [shortRho_scale]
    unfold X
    rw [shortDiag_adj,shortDiag_mul,e]
  have jx : shortJ*X=X := by
    unfold X
    rw [shortJ_diag,shortDiag_mul,one_mul]
  have hx := (Positive.gram_rate shortRho_flat (meet_positive shortP_flat.1 shortQ_flat.1)
    r _ he).mpr (short_new r).le
  rw [augmentedTests,image_insert_eq,image_singleton,two_gram_eq] at hx
  have eq (Y : Space 4) : shortJ*Y=Y ↔ supportProj (Real.exp r • shortP)*Y=Y ∧
      supportProj (Real.exp r • shortQ)*Y=Y := by
    simpa only [supportProj,moment_exp_scale shortP_flat.1,moment_exp_scale shortQ_flat.1,
      zero_mul,Real.exp_zero,one_smul] using short_meet Y
  have hullX := meet_slice (shortP_flat.1.smul (Real.exp_pos r).le)
    (shortQ_flat.1.smul (Real.exp_pos r).le) eq jx hx

  have lim : ‖meetMinor X 0 1‖ ≤ z := by
    apply hullX _ (meet_minor_poly 0 1)
    rintro Y ⟨hY,jY⟩
    obtain ⟨h,hh,w⟩ := short_slice r jY hY
    exact w.trans (k h hh)
  unfold X at lim
  rw [meet_minor_root,e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tt] at lim
  exact lim

theorem short_joint (r : ℝ) : IsGreatest (shortCap r '' Icc (0:ℝ) 1)
    (Real.exp (shortNew r)/2) := by
  obtain ⟨h,hh,z⟩ := short_max r
  refine ⟨⟨h,hh,le_antisymm (short_below r hh) (short_upper r z)⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact short_below r ht

theorem short_exact_gap (r : ℝ) : shortOld r < shortNew r ↔
    r ∈ Ioo shortR0 (shortR0 + 3/10*Real.log 2) := by
  rw [← short_cap_strict_iff]
  refine ⟨?_,short_strict⟩
  intro strict
  obtain ⟨h,hh,v⟩ := (short_joint r).1
  have a := (short_floor r).trans_lt
    (div_lt_div_of_pos_right (Real.exp_lt_exp.mpr strict) (by norm_num : (0:ℝ)<2))
  rw [← v] at a
  refine ⟨h,⟨hh.1.lt_of_ne ?_,hh.2.lt_of_ne ?_⟩,a⟩
  · rintro rfl
    exact a.not_ge (le_max_left _ _)
  · rintro rfl
    exact a.not_ge (le_max_right _ _)

end QuantumSpectral
