import QuantumCommon.SharedCenter

namespace QuantumCommon
open CatalystCenterPetz Matrix BlockDiagMemory
open scoped ComplexOrder

noncomputable def fullFlag (p : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal (if p then ![1/3,2/3] else ![2/3,1/3])

theorem full_flag_pd (p : Bool) : (fullFlag p).PosDef := by
  rw [fullFlag,posDef_diagonal_iff]
  intro i
  cases p <;> fin_cases i <;> norm_num

theorem full_flag_valid (p : Bool) : IsQuantumState (fullFlag p) := by
  refine ⟨(full_flag_pd p).posSemidef,?_⟩
  cases p <;> norm_num [fullFlag,Matrix.trace,Fin.sum_univ_two]

theorem full_flag_top (p : Bool) : LinearMap.range (fullFlag p).mulVecLin = ⊤ :=
  LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (full_flag_pd p).isUnit)

theorem full_flag_ne : fullFlag true ≠ fullFlag false := by
  intro h
  have e := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  norm_num [fullFlag] at e

def thinFlag (p : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if p then single 0 0 1 else single 1 1 1

theorem thin_flag_valid (p : Bool) : IsQuantumState (thinFlag p) := by
  have aux (i : Fin 2) : IsQuantumState (single i i (1:ℂ)) :=
    ⟨by simpa using Matrix.posSemidef_self_mul_conjTranspose (single i i (1:ℂ)),
      Matrix.trace_single_eq_same _ _⟩
  cases p
  · exact aux 1
  · exact aux 0

theorem thin_flag_ne : LinearMap.range (thinFlag true).mulVecLin ≠
    LinearMap.range (thinFlag false).mulVecLin := by
  intro h
  have hm : (thinFlag true).mulVecLin (fun _ => 1) ∈ LinearMap.range (thinFlag false).mulVecLin :=
    h ▸ LinearMap.mem_range_self _ _
  obtain ⟨v,hv⟩ := hm
  have eq := congrFun hv 0
  simp [thinFlag,Matrix.mulVec,dotProduct,Matrix.single_apply] at eq

variable {h a b d e : ℕ} {X : Experiment h a} {K : Experiment h d} {L : Experiment h e}

def LinkedEqual (X : Experiment h a) (D : MinimalCatalystCentralDecomp K)
    (i j : Fin h) : Prop := Coactive D i j ∧ X i = X j

theorem shared_two_components (hb : 0 < b) (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    {Y : Experiment h b} (hy : IsValidExperiment Y) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) :
    0 < catalyticAsymptoticRate X Y K ↔
      (∀ i j, Relation.EqvGen (LinkedEqual X D) i j → Y i = Y j) ∧
      (∀ i j, Relation.EqvGen (Coactive D) i j →
        LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin) := by
  rw [shared_fixed_positive hb hx he hy hk D]
  refine and_congr_left' ⟨fun h₁ i j h₂ => ?_, fun q i j u v => q i j (.rel i j ⟨u,v⟩)⟩
  induction h₂ with
  | rel i j h => exact h₁ i j h.1 h.2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

end QuantumCommon
