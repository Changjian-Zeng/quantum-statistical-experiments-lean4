import QuantumCommon.EdgeRegionScalar
import QuantumCommon.SingularPairProfile

/-! Two commuting qutrit states with all common mass on the first
coordinate. The other coordinates are private to each state. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder

def crossLeft (x : ℝ) : Sq (Fin 3) := diagonal ![(x:ℂ),1-x,0]
def crossRight (x : ℝ) : Sq (Fin 3) := diagonal ![(x:ℂ),0,1-x]

private def rowL (x : ℝ) : Fin 3 → ℝ := ![x,1-x,0]
private def rowR (x : ℝ) : Fin 3 → ℝ := ![x,0,1-x]

variable {x y : ℝ}

private theorem rowL_nn (hx : x ∈ Set.Icc (0:ℝ) 1) : ∀ i, 0 ≤ rowL x i := by
  intro i
  fin_cases i
  · exact hx.1
  · exact sub_nonneg.mpr hx.2
  · exact le_rfl

private theorem rowR_nn (hx : x ∈ Set.Icc (0:ℝ) 1) : ∀ i, 0 ≤ rowR x i := by
  intro i
  fin_cases i
  · exact hx.1
  · exact le_rfl
  · exact sub_nonneg.mpr hx.2

private theorem rowL_eq (x : ℝ) :
    crossLeft x = diagonal fun i => (rowL x i : ℂ) := by
  unfold crossLeft
  congr 1
  funext i
  fin_cases i <;> simp [rowL]

private theorem rowR_eq (x : ℝ) :
    crossRight x = diagonal fun i => (rowR x i : ℂ) := by
  unfold crossRight
  congr 1
  funext i
  fin_cases i <;> simp [rowR]

theorem crossLeft_state (hx : x ∈ Set.Icc (0:ℝ) 1) : IsQuantumState (crossLeft x) := by
  constructor
  · rw [rowL_eq, posSemidef_diagonal_iff]
    exact fun i => Complex.nonneg_iff.mpr ⟨rowL_nn hx i, rfl⟩
  · simp [crossLeft, trace_diagonal, Fin.sum_univ_succ]

theorem crossRight_state (hx : x ∈ Set.Icc (0:ℝ) 1) : IsQuantumState (crossRight x) := by
  constructor
  · rw [rowR_eq, posSemidef_diagonal_iff]
    exact fun i => Complex.nonneg_iff.mpr ⟨rowR_nn hx i, rfl⟩
  · simp [crossRight, trace_diagonal, Fin.sum_univ_succ]

theorem cross_profile (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (crossLeft x) (crossRight y) s = edgeSeg x y s := by
  have hL : crossLeft x = (1 : Sq (Fin 3)) * diagonal (fun i => (rowL x i : ℂ)) *
      (1 : Sq (Fin 3))ᴴ := by simp [rowL_eq]
  have hR : crossRight y = (1 : Sq (Fin 3)) * diagonal (fun i => (rowR y i : ℂ)) *
      (1 : Sq (Fin 3))ᴴ := by simp [rowR_eq]
  rw [profile_eq isUnit_one (rowL_nn hx) (rowR_nn hy) hL hR hs]
  by_cases h : 0 < x ∧ 0 < y <;>
    simp [edgeSeg, pressure, Fin.sum_univ_succ, sharedWeight, sharedRatio, colMass, rowL, rowR, h]

theorem cross_endpoint (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    commonProfile (crossLeft x) (crossRight y) 0 = x ∧
    commonProfile (crossLeft x) (crossRight y) 1 = y := by
  have e := @cross_profile x y ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩
  rw [e (s:=0) ⟨le_rfl,zero_le_one⟩, e (s:=1) ⟨zero_le_one,le_rfl⟩]
  simp [edgeSeg, hx.1, hy.1, Real.exp_log (div_pos hy.1 hx.1), mul_div_cancel₀ _ hx.1.ne']

theorem cross_root (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    commonRoot (crossLeft x) (crossRight y) = min x y := by
  have h := profile_min (crossLeft_state hx).1 (crossRight_state hy).1
  have e : commonProfile (crossLeft x) (crossRight y) '' Set.Icc (0:ℝ) 1 =
      edgeSeg x y '' Set.Icc (0:ℝ) 1 := Set.image_congr fun _ hs => cross_profile hx hy hs
  rw [e] at h
  exact h.unique (edge_seg_min hx.1 hy.1)

end QuantumCommon
