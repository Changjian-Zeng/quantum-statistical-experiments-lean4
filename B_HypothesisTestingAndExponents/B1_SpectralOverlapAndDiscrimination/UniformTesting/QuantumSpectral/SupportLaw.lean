import QuantumSpectral.ShearCost
import QuantumSpectral.SupportMax
import Mathlib.Analysis.Real.Pi.Bounds

/-! A single optimal multiplier for all lengths on a fixed list of labels. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

def shearFactors (k : ℕ) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ Supports k shearFamily (t • (1 : Space 2))}

def stateFactors (k : ℕ) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ Supports k shearState (s • white)}

theorem zero_in_shear {k : ℕ} (hk : 0 < k) : 0 ∈ shearFactors k := by
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let p := fun _ : Fin k => (1 : Circle)
  refine ⟨le_rfl,p,?_⟩
  rw [zero_smul]
  apply (tensor_dominance (fun i => (shear_positive (p i)).posSemidef)
    PosSemidef.zero).1.mp
  intro n f hf
  exact ⟨⟨0,hk⟩,hf.order PosSemidef.zero (shear_positive 1).posSemidef
    (shear_positive 1).posSemidef.nonneg⟩

theorem normalize_greatest {k : ℕ} {t : ℝ} (ht : IsGreatest (shearFactors k) t) :
    IsGreatest (stateFactors k) ((2/3:ℝ)*t) := by
  refine ⟨⟨mul_nonneg (by norm_num) ht.1.1, (scaled_support k t).mpr ht.1.2⟩,?_⟩
  rintro s ⟨hs,supp⟩
  let u := s/(2/3)
  have pos : (0:ℝ) < 2/3 := by norm_num
  have e : (2/3:ℝ)*u = s := mul_div_cancel₀ s pos.ne'
  have hu : u ∈ shearFactors k := by
    refine ⟨div_nonneg hs pos.le,(scaled_support k u).mp ?_⟩
    rwa [e]
  exact e.symm.le.trans (mul_le_mul_of_nonneg_left (ht.2 hu) pos.le)

theorem inverse_square (k : ℕ) (hk : 0 < k) :
    ∃ t : ℝ, IsGreatest (shearFactors k) t ∧ IsGreatest (stateFactors k) ((2/3:ℝ)*t) ∧
      1/((2:ℝ)^19*k^2) ≤ 1-t ∧ 1-t ≤ (1+Real.sqrt 2)*Real.pi^2/(2*k^2) := by
  have cap (t : ℝ) (ht : 0 ≤ t) (hs : Supports k shearFamily (t • (1 : Space 2))) : t ≤ 1 := by
    have h := finite_loss hk ht hs
    have pos : 0 ≤ 1/((2:ℝ)^19*k^2) := by positivity
    exact sub_nonneg.mp (pos.trans h)
  obtain ⟨t,best⟩ := support_max shear_continuous 1 k 1 ⟨0,zero_in_shear hk⟩ cap
  refine ⟨t,best,normalize_greatest best,finite_loss hk best.1.1 best.1.2,?_⟩
  by_cases two : 2 ≤ k
  · obtain ⟨pos,gap,p,h,_⟩ := grid_upper two
    exact (sub_le_sub_left (best.2 ⟨pos.le,p,h⟩) 1).trans gap
  have ek : k = 1 := by omega
  rw [ek,Nat.cast_one,one_pow,mul_one]
  have lo : 0 ≤ t := best.1.1
  have pi := Real.pi_gt_three
  have nn : 0 ≤ Real.sqrt 2 * Real.pi^2 := by positivity
  nlinarith only [lo,pi,nn]

end QuantumSpectral