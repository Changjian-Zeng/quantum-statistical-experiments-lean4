import QuantumCommon.PSDRoot
import QuantumCommon.ScaleBlock
import QuantumCommon.MaskScale
import QuantumCommon.EdgeExpose

/-! Recover a whole family of quantities from the operational limiting
root. The tilt is applied to the second input before tensor powers. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Real
open scoped ComplexOrder

variable {I : Type} [Fintype I] {A B V : Sq I} {a b : I → ℝ}

def tiltValues (A B : Sq I) (s : ℝ) :=
  Set.range fun t : ℝ => exp (-(s*t)) * commonRoot A (tiltRow B t)

def commonProfile (A B : Sq I) (s : ℝ) := sSup (tiltValues A B s)

variable [DecidableEq I]

theorem scale_profile_le (hv : IsUnit V) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ) (t : ℝ) :
    let P := pressure (sharedWeight (colMass V) a b) (sharedRatio a b)
    IsLeast ((fun s => exp (s*t) * P s) '' Set.Icc 0 1) (commonRoot A (tiltRow B t)) := by
  have hb' : ∀ i, 0 ≤ exp t * b i := fun i => mul_nonneg (exp_pos t).le (hb i)
  obtain ⟨s,hs,he,hm,_⟩ := pair_root_formula hv ha hb' ea (scaled_diag eb t)
  rw [scaled_pressure] at he
  refine ⟨⟨s,hs,he.symm⟩, ?_⟩
  rintro _ ⟨r,hr,rfl⟩
  have h := hm r hr
  rw [scaled_pressure,scaled_pressure] at h
  exact he.le.trans h

theorem profile_max (hv : IsUnit V) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (tiltValues A B s)
      (pressure (sharedWeight (colMass V) a b) (sharedRatio a b) s) := by
  let P := pressure (sharedWeight (colMass V) a b) (sharedRatio a b)
  have hx (t : ℝ) := scale_profile_le hv ha hb ea eb t
  constructor
  · obtain ⟨t,ht⟩ := expose_pressure
      (sharedWeight_nonneg (fun i => (colMass_pos hv i).le) a b) (sharedRatio a b) s
    have h : IsLeast ((fun r => exp (r*t) * P r) '' Set.Icc 0 1) (exp (s*t) * P s) := by
      refine ⟨⟨s,hs,rfl⟩, ?_⟩
      rintro _ ⟨r,_,rfl⟩
      exact ht r
    refine ⟨t,?_⟩
    change exp (-(s*t)) * commonRoot A (tiltRow B t) = P s
    rw [(hx t).unique h, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · rintro _ ⟨t,rfl⟩
    have hh : commonRoot A (tiltRow B t) ≤ exp (s*t) * P s := (hx t).2 ⟨s,hs,rfl⟩
    have hw := mul_le_mul_of_nonneg_left hh (exp_pos (-(s*t))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hw
    exact hw

theorem profile_eq (hv : IsUnit V) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile A B s = pressure (sharedWeight (colMass V) a b) (sharedRatio a b) s :=
  (profile_max hv ha hb ea eb hs).csSup_eq

theorem profile_attained (ha : A.PosSemidef) (hb : B.PosSemidef)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (tiltValues A B s) (commonProfile A B s) := by
  obtain ⟨V,a,b,hv,h₁,h₂,ea,eb⟩ := exists_psd_pair ha hb
  rw [profile_eq hv h₁ h₂ ea eb hs]
  exact profile_max hv h₁ h₂ ea eb hs

theorem profile_nn (ha : A.PosSemidef) (hb : B.PosSemidef)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 ≤ commonProfile A B s := by
  obtain ⟨t,ht⟩ := (profile_attained ha hb hs).1
  rw [← ht]
  exact mul_nonneg (exp_pos _).le (psd_root_nn ha (tiltRow_psd hb t))

theorem profile_min (ha : A.PosSemidef) (hb : B.PosSemidef) :
    IsLeast (commonProfile A B '' Set.Icc 0 1) (commonRoot A B) := by
  obtain ⟨V,a,b,hv,h₁,h₂,ea,eb⟩ := exists_psd_pair ha hb
  obtain ⟨s,hs,he,hm,_⟩ := pair_root_formula hv h₁ h₂ ea eb
  refine ⟨⟨s,hs,(profile_eq hv h₁ h₂ ea eb hs).trans he.symm⟩, ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rw [profile_eq hv h₁ h₂ ea eb ht,he]
  exact hm t ht

end QuantumCommon
