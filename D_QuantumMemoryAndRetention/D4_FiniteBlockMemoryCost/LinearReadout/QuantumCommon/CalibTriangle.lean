import QuantumCommon.SynthesisCore

/-! Three classical densities: every pair converts exactly in one copy,
but the common experiment has zero rate. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

def halfPair {ι : Type} [DecidableEq ι] (i j : ι) : Matrix ι ι ℂ :=
  (1/2 : ℂ) • (single i i (1:ℂ) + single j j (1:ℂ))

theorem half_pair_valid {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    IsQuantumState (halfPair i j) := by
  have h (k : ι) : (single k k (1:ℂ)).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose (single k k (1:ℂ))
  constructor
  · exact ((h i).add (h j)).smul (show (0:ℂ) ≤ 1/2 by simp)
  · rw [halfPair,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_single_eq_same,
      Matrix.trace_single_eq_same,smul_eq_mul]
    norm_num

def triangleSource (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ := halfPair 0 i.succ
def triangleTarget (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := halfPair (i+1) (i+2)

def triangleTransfer (g : Fin 4 → Fin 3) : CPTPMap (Fin 4) (Fin 3) where
  krausLen := 4
  kraus x := single (g x) x 1
  trace_preserving := by simp [Matrix.sum_single_one]

theorem triangle_transfer_point (g : Fin 4 → Fin 3) (x : Fin 4) :
    (triangleTransfer g).apply (single x x 1) = single (g x) (g x) 1 := by
  change (∑ z : Fin 4, single (g z) z (1:ℂ) * single x x 1 * (single (g z) z 1)ᴴ) = _
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hy, Matrix.zero_mul]
  · simp

theorem triangle_transfer_row (g : Fin 4 → Fin 3) (i : Fin 3)
    (h : (g 0 = i+1 ∧ g i.succ = i+2) ∨ (g 0 = i+2 ∧ g i.succ = i+1)) :
    (triangleTransfer g).apply (triangleSource i) = triangleTarget i := by
  rw [triangleSource,triangleTarget,halfPair,halfPair,CPTPMap.apply_smul,CPTPMap.apply_add,
    triangle_transfer_point,triangle_transfer_point]
  rcases h with h|h
  · rw [h.1,h.2]
  · rw [h.1,h.2,add_comm]

theorem triangle_pair_exact (i j : Fin 3) :
    ∃ Φ : CPTPMap (Fin 4) (Fin 3), Φ.apply (triangleSource i) = triangleTarget i ∧
      Φ.apply (triangleSource j) = triangleTarget j := by
  have h : ∀ a b : Fin 3, ∃ u v w : Fin 3,
      ((u = a+1 ∧ v = a+2) ∨ (u = a+2 ∧ v = a+1)) ∧
      ((u = b+1 ∧ w = b+2) ∨ (u = b+2 ∧ w = b+1)) ∧ (b = a → v = w) := by decide
  obtain ⟨u,v,w,hi,hj,he⟩ := h i j
  let g : Fin 4 → Fin 3 := fun x => if x = 0 then u else if x = i.succ then v else w
  have hzero : g 0 = u := by simp [g]
  have hfirst : g i.succ = v := by simp [g]
  have hsecond : g j.succ = w := by
    by_cases hji : j = i
    · rw [hji,hfirst,he hji]
    · simp [g,hji]
  exact ⟨triangleTransfer g,triangle_transfer_row g i (by rwa [hzero,hfirst]),
    triangle_transfer_row g j (by rwa [hzero,hsecond])⟩

theorem triangle_source_common :
    InCommon triangleSource Set.univ (Pi.single 0 1) := by
  intro i _
  refine ⟨Pi.single 0 2, ?_⟩
  simp only [Matrix.mulVecLin_apply, triangleSource, halfPair, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.single_mulVec_eq]
  simp [smul_smul]

theorem triangle_target_zero (v : Fin 3 → ℂ)
    (h : InCommon triangleTarget Set.univ v) : v = 0 := by
  have hh : ∀ i : Fin 3, i ≠ i+1 ∧ i ≠ i+2 := by decide
  funext i
  obtain ⟨w,hw⟩ := h i (Set.mem_univ i)
  rw [← hw]
  simp [triangleTarget,halfPair,Matrix.single_mulVec_eq,(hh i).1,(hh i).2]

theorem triangle_fails_tests : ¬ SupportTests triangleSource triangleTarget := by
  intro h
  have hu : Crosses triangleSource Set.univ Set.univ := by
    refine (crosses_self _ _).mpr ⟨Pi.single 0 1,triangle_source_common,?_⟩
    intro he
    have hh := congrFun he 0
    simp at hh
  exact no_cross_of_zero _ _ triangle_target_zero (h.2.2 _ _ hu)

theorem triangle_rate_zero :
    CatalystCenterPetz.unassistedAsymptoticRate triangleSource triangleTarget = 0 :=
  rate_zero_of_failed_test
    ((center_valid_iff _).mpr (fun _ => half_pair_valid _ _))
    ((center_valid_iff _).mpr (fun _ => half_pair_valid _ _)) triangle_fails_tests

end QuantumCommon
