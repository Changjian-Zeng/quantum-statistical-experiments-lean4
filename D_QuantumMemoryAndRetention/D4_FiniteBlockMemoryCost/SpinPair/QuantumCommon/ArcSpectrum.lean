import QuantumCommon.BandMargins

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

def arcOpp (c s u : ℝ) : ℝ := s * √(1-u^2) - c*u

def arcAlong (c s u : ℝ) : ℝ := c * √(1-u^2) + s*u

theorem arc_range {c s u : ℝ} (hc : 0 < c) (hs : 0 < s) (h : c^2+s^2=1)
    (hu : 0 ≤ u) (hu' : u ≤ s) :
    0 < √(1-u^2) ∧ 0 ≤ arcOpp c s u ∧ 0 < arcAlong c s u ∧
    (u < s → 0 < arcOpp c s u) := by
  have he : 0 < 1-u^2 := by nlinarith
  have hv := sqrt_pos.2 he
  have ht : (s*√(1-u^2))^2 - (c*u)^2 = s^2-u^2 := by
    rw [mul_pow,mul_pow,sq_sqrt he.le]
    linear_combination -u^2*h
  unfold arcOpp arcAlong
  refine ⟨hv,sub_nonneg.mpr (le_of_sq_le_sq (by nlinarith) (by positivity)),by positivity,?_⟩
  intro hlt
  exact sub_pos.mpr (by nlinarith [mul_pos hs hv,mul_nonneg hc.le hu])

theorem arc_spectrum {c s u v ℓ D : ℝ}
    (h : c^2+s^2=1) (hv : u^2+v^2=1)
    (ht : ℓ*(u*v)=(s*v-c*u)*(c*v+s*u)) (hu : 0 < u*v)
    (hD : D*(u*v)=s*c) (hd : 0 < D) :
    let e := targetRoot s ℓ
    ℓ+1-2*e=D ∧ s^2=e+D*u^2 ∧ ℓ+c^2=e+D*v^2 ∧
    ∀ i j : ℝ, ℓ*i^2 + (s*j-c*i)^2 = e*(i^2+j^2)+D*(u*j-v*i)^2 := by
  have ht' : ℓ+1=2*s^2 + D*(v^2-u^2) := by
    apply mul_right_cancel₀ hu.ne'
    linear_combination ht + (u^2-v^2)*hD - u*v*h
  let e := s^2-D*u^2
  have htr : ℓ+1=2*e+D := by
    unfold e
    linear_combination ht' + D*hv
  have hs : s^2=e+D*u^2 := by unfold e; ring
  have hc : ℓ+c^2=e+D*v^2 := by linear_combination htr + h - hs - D*hv
  have hdet : ℓ*s^2=e*(e+D) := by
    calc
      _ = s^2*(ℓ+c^2)-(s*c)^2 := by ring
      _ = (e+D*u^2)*(e+D*v^2)-(D*(u*v))^2 := by rw [← hs,← hc,hD]
      _ = _ := by linear_combination e*D*hv
  have he : targetRoot s ℓ=e := by
    have hex : (ℓ+1)^2-4*ℓ*s^2=D^2 := by
      rw [htr]
      linear_combination -4*hdet
    rw [targetRoot,hex,sqrt_sq hd.le,htr]
    ring
  dsimp only
  rw [he]
  refine ⟨by linarith,hs,hc,?_⟩
  intro i j
  linear_combination i^2*hc + j^2*hs + 2*i*j*hD

end QuantumCommon
