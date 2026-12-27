import QuantumCommon.JdAct
import QuantumCommon.Positive

/-! A two-copy block produces a two-sector auxiliary and a
single-copy conversion with an exact product return. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker
set_option maxHeartbeats 1200000

variable {I J U V τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {X : τ → Sq I} {Y : τ → Sq J}

theorem row_pair_branches (Φ : CPTPMap I J) (Ψ : CPTPMap U V) :
    ∃ T : CPTPMap (I ⊕ U) (J ⊕ V), ∀ (P : Sq I) (Q : Sq U),
      T.apply (fromBlocks P 0 0 Q) = fromBlocks (Φ.apply P) 0 0 (Ψ.apply Q) := by
  let L : CPTPMap J (J ⊕ V) :=
    ⟨⟨1,fun _ => fcLeft J V⟩,by simp [fcLeft_iso]⟩
  let R : CPTPMap V (J ⊕ V) :=
    ⟨⟨1,fun _ => fcRight J V⟩,by simp [fcRight_iso]⟩
  obtain ⟨T,hT⟩ := fcJoin (L.comp Φ) (R.comp Ψ)
  refine ⟨T,fun P Q => ?_⟩
  rw [hT,jdAct_left,jdAct_right,CPTPMap.comp_apply,CPTPMap.comp_apply,jdAct_split]
  simp [L,R,CPTPMap.apply,CPMap.apply]

theorem row_pair_split (I : Type) [Fintype I] [DecidableEq I] :
    ∃ T : CPTPMap I (I ⊕ I), ∀ P,
      T.apply P = fromBlocks ((1/2:ℝ) • P) 0 0 ((1/2:ℝ) • P) := by
  let C : CPMap I (I ⊕ I) :=
    ⟨2, ![Real.sqrt (1/2) • fcLeft I I,Real.sqrt (1/2) • fcRight I I]⟩
  have hh : 0 ≤ (1/2:ℝ) := by norm_num
  have e : C.krausSum = 1 := by
    simp only [C,CPMap.krausSum,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,fcLeft_iso,fcRight_iso,
      smul_smul,Real.mul_self_sqrt hh,← add_smul]
    norm_num
  refine ⟨⟨C,e⟩,fun P => ?_⟩
  change C.apply P = _
  rw [jdAct_split]
  simp only [C,CPMap.apply,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt hh]

def rowPair (X : τ → Sq I) (Y : τ → Sq J) (i : τ) : Sq (I ⊕ J) :=
  fromBlocks ((1/2:ℝ) • X i) 0 0 ((1/2:ℝ) • Y i)

theorem row_pair_prepare (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (step : plainBlocks X Y 2 2) :
    Exact (fun i => tensorPowerMat (X i) 2) (rowPair X Y) := by
  obtain ⟨Φ,e⟩ := (plain_one_iff X X 2).mp (discard_power X (fun i => (hx i).2) (by decide))
  have g : plainBlocks X Y 2 1 :=
    exact_trans step (discard_power Y (fun i => (hy i).2) (by decide))
  obtain ⟨Ψ,f⟩ := (plain_one_iff X Y 2).mp g
  obtain ⟨S,s⟩ := row_pair_split (Fin 2 → I)
  obtain ⟨T,t⟩ := row_pair_branches Φ Ψ
  refine ⟨T.comp S,fun i => ?_⟩
  rw [CPTPMap.comp_apply,s,t,← Complex.coe_smul,Φ.apply_smul,Ψ.apply_smul,
    e i,f i,Complex.coe_smul,Complex.coe_smul]
  rfl

theorem row_pair_square (step : plainBlocks X Y 2 2) :
    Exact (fun i => X i ⊗ₖ X i) (fun i => Y i ⊗ₖ Y i) := by
  have e {D : Type} (M : Sq D) : tensorPowerMat M 2 =
      (M ⊗ₖ M).submatrix (finTwoArrowEquiv D) (finTwoArrowEquiv D) := by
    ext x y : 1
    rw [tensorPowerMat_apply,Fin.prod_univ_two]
    rfl
  apply (common_relabel_iff (finTwoArrowEquiv I) (finTwoArrowEquiv J)
    (fun i => X i ⊗ₖ X i) (fun i => Y i ⊗ₖ Y i)).mpr
  simp only [← e]
  exact step

theorem row_pair_return (step : plainBlocks X Y 2 2) :
    Exact (fun i => X i ⊗ₖ rowPair X Y i) (fun i => Y i ⊗ₖ rowPair X Y i) := by
  obtain ⟨Φ,hΦ⟩ := row_pair_square step
  obtain ⟨T,t⟩ := row_pair_branches Φ (CPTPMap.id (I × J))
  let a := Equiv.prodSumDistrib I I J
  let b := (Equiv.prodSumDistrib J I J).trans
    ((Equiv.sumCongr (Equiv.prodComm J I) (Equiv.refl (J × J))).trans (Equiv.sumComm _ _))
  let P (i : τ) := (1/2:ℝ) • (X i ⊗ₖ X i)
  let Q (i : τ) := (1/2:ℝ) • (X i ⊗ₖ Y i)
  let R (i : τ) := (1/2:ℝ) • (Y i ⊗ₖ Y i)
  have g (i : τ) : X i ⊗ₖ rowPair X Y i = (fromBlocks (P i) 0 0 (Q i)).submatrix a a := by
    ext ⟨x,u|u⟩ ⟨y,v|v⟩ : 1 <;>
      simp [P,Q,rowPair,a,kroneckerMap_apply,Complex.real_smul] <;> ring
  have k (i : τ) : Y i ⊗ₖ rowPair X Y i = (fromBlocks (R i) 0 0 (Q i)).submatrix b b := by
    ext ⟨x,u|u⟩ ⟨y,v|v⟩ : 1 <;>
      simp [R,Q,rowPair,b,kroneckerMap_apply,Complex.real_smul] <;> ring
  refine ⟨relabel a b T,fun i => ?_⟩
  have ee : Φ.apply (P i) = R i := by
    unfold P R
    rw [← Complex.coe_smul,Φ.apply_smul,hΦ i,Complex.coe_smul]
  dsimp only
  rw [g i,k i,relabel_apply,t,ee,CPTPMap.id_apply]

theorem row_prepared_pair (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (step : plainBlocks X Y 2 2) :
    ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (K : τ → Sq H),
      (∀ i, IsQuantumState (K i)) ∧ Exact (fun i => tensorPowerMat (X i) 2) K ∧
      Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i) := by
  have p := row_pair_prepare hx hy step
  refine ⟨I ⊕ J,inferInstance,inferInstance,rowPair X Y,?_,p,row_pair_return step⟩
  obtain ⟨T,hT⟩ := p
  intro i
  rw [← hT i]
  have h := tensorPowerMat_isQuantumState (hx i) 2
  exact ⟨T.apply_posSemidef h.1,(T.apply_trace _).trans h.2⟩

end QuantumCommon
