import QuantumCommon.ArcRootWordPowered
import QuantumCommon.ArcSlackShiftBlocks

/-! Analytic deformation of the relative letters, with all shifts fixed. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Set Topology
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1100000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}

theorem arcRootShiftedAt_power (u : τ) (hx : ∀ i, State (X i)) (n : ℕ) (l : List (τ × ℤ)) (t : ℝ) :
    arcRootShiftedAt (fun i => tensorPowerMat (X i) n) u l t = arcRootShiftedAt X u l t ^ n := by
  have e : indexWord (arcRootLetterAt (fun i => tensorPowerMat (X i) n) u t) l =
      tensorPowerMat (indexWord (arcRootLetterAt X u t) l) n := by
    induction l with
    | nil =>
      change 1 = tensorPowerMat (1 : Sq I) n
      rw [tensorPowerMat_one]
    | cons i l ih =>
      have h : arcRootLetterAt (fun j => tensorPowerMat (X j) n) u t i =
          tensorPowerMat (arcRootLetterAt X u t i) n := by
        have h' : indexRelative (tensorPowerMat (X u) n) (tensorPowerMat (X i.1) n) =
            tensorPowerMat (indexRelative (X u) (X i.1)) n := by
          simp only [indexRelative,index_mpow_tensorPower (hx u).1,tensorPowerMat_mul]
        simp only [arcRootLetterAt,arcRootShift,h',index_mpow_tensorPower (hx u).1,
          index_mpow_tensorPower (indexRelative_pos (hx u).1 (hx i.1).1),tensorPowerMat_mul]
      simp only [indexWord,List.map_cons,List.prod_cons,h] at ih ⊢
      rw [ih,tensorPowerMat_mul]
  rw [arcRootShiftedAt,arcRootShiftedAt,e,tensorPowerMat_mul,tensorPowerMat_trace]

theorem arcSlackShift_iff (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    {q p : ℕ} :
    (∀ l, arcRootShifted X u l ^ q = arcRootShifted Y u l ^ p) ↔
      plainBlocks X Y q p ∧ plainBlocks Y X p q := by
  refine ⟨arcSlackShift_blocks u hx hy,fun h l => ?_⟩
  have e := arcRootShifted_necessary u (arcSlackShift_state hx q) (arcSlackShift_state hy p)
    h.1 h.2 l
  rwa [arcSlackShift_power u (hx u).1,arcSlackShift_power u (hy u).1] at e

end QuantumCommon
