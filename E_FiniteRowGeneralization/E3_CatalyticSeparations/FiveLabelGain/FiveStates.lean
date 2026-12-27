import FiveWeights

namespace FiveLabelGain
open Matrix BlockDiagMemory
open scoped ComplexOrder

def sign (p : Bool) : ℂ := if p then 1 else -1

def X : Row → Matrix Src Src ℂ
  | .inl _ => single e e 1
  | .inr (g,p) =>
    single e e ((1/2 : ℚ) : ℂ) + single (f g) (f g) ((1/2 : ℚ) : ℂ) +
    single e (f g) (sign p * ((1/2 : ℚ) : ℂ)) + single (f g) e (sign p * ((1/2 : ℚ) : ℂ))

def Y : Row → Matrix Tgt Tgt ℂ
  | .inl _ => single 0 0 1
  | .inr (_,p) => !![((3/4 : ℚ) : ℂ), sign p * ((23/100 : ℚ) : ℂ);
                    sign p * ((23/100 : ℚ) : ℂ), ((1/4 : ℚ) : ℂ)]

def label : Row → G → ℝ
  | .inl _ => fun _ => ((1 / 5 : ℚ) : ℝ)
  | .inr (g,_) => fun t => K t g

def Z (i : Row) : Matrix G G ℂ := diagonal fun t => (label i t : ℂ)

theorem Z_faithful (i : Row) : IsFaithfulState (Z i) := by
  constructor
  · apply PosDef.diagonal
    intro t
    have h : 0 < label i t := by
      rcases i with _ | ⟨g,p⟩
      · norm_num [label]
      · exact K_pos t g
    exact_mod_cast h
  · rw [Z, trace_diagonal]
    have h : ∑ t, label i t = 1 := by
      rcases i with _ | ⟨g,p⟩
      · norm_num [label, G]
      · exact sum_K g
    exact_mod_cast h

theorem Z_range (i : Row) : LinearMap.range (Z i).mulVecLin = ⊤ :=
  LinearMap.range_eq_top.mpr (mulVec_surjective_iff_isUnit.mpr (Z_faithful i).1.isUnit)

theorem pure_basis {α : Type} [Fintype α] [DecidableEq α] (j : α) :
    IsQuantumState (single j j 1 : Matrix α α ℂ) := by
  have h : (single j j 1 : Matrix α α ℂ) = vecProj (fun k => if j = k then 1 else 0) := by
    ext x y
    by_cases hx : j = x <;> by_cases hy : j = y <;>
      simp [vecProj_apply, single_apply, hx, hy]
  rw [h]
  apply vecProj_isQuantumState
  simp [apply_ite]

def ray (g : G) (p : Bool) : Src → ℂ
  | .inl _ => sign p
  | .inr s => if s = g then 1 else 0

theorem X_ray (g : G) (p : Bool) :
    X (.inr (g,p)) = (1/2 : ℂ) • vecProj (ray g p) := by
  ext i j
  rcases i with ⟨⟩ | s <;> rcases j with ⟨⟩ | t <;> cases p <;>
    simp [X, e, f, ray, sign, vecProj_apply, single_apply, eq_comm, ite_and] <;>
    split_ifs <;> ring

theorem X_state (i : Row) : IsQuantumState (X i) := by
  rcases i with _ | ⟨g,p⟩
  · exact pure_basis e
  rw [X_ray]
  constructor
  · exact (vecProj_posSemidef _).smul (show (0:ℂ) ≤ 1/2 by positivity)
  · rw [trace_smul, vecProj_trace, Fintype.sum_sum_type]
    cases p <;> norm_num [ray, sign, apply_ite]

theorem Y_faithful (g : G) (p : Bool) : IsFaithfulState (Y (.inr (g,p))) := by
  constructor
  · have h : Y (.inr (g,p)) =
        diagonal (![13/25, 1/50] : Tgt → ℂ) +
          (23/100 : ℂ) • vecProj (![sign p, 1] : Tgt → ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> cases p <;>
        norm_num [Y, sign, diagonal_apply, vecProj_apply]
    rw [h]
    apply PosDef.add_posSemidef
    · apply PosDef.diagonal
      intro i
      fin_cases i <;> norm_num
    · exact (vecProj_posSemidef _).smul (show (0:ℂ) ≤ 23/100 by positivity)
  · norm_num [Y, trace, Fin.sum_univ_two]

theorem Y_state (i : Row) : IsQuantumState (Y i) := by
  rcases i with _ | ⟨g,p⟩
  · exact pure_basis (0 : Tgt)
  · exact (Y_faithful g p).isQuantumState

end FiveLabelGain
