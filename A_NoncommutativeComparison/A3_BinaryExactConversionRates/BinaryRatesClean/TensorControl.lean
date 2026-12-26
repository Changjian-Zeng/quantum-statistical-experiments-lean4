import PowerMesh

noncomputable section
namespace WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
    {P : U → Sq I} {x : U → ℝ} {h D : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem expo_tensor (P : U → Sq I) (x : U → ℝ) (s : ℝ) (n : ℕ) :
    expo (fun f : Fin n → U => jdInitialWord (fun j => P (f j)))
      (fun f => ∑ j, x (f j)) s = tensorPowerMat (expo P x s) n := by
  rw [expo,binEval,expo,binEval,atAngle_word_sum]
  apply Finset.sum_congr rfl
  intro f _
  ext a b : 1
  simp only [Matrix.smul_apply, jdInitialWord, Matrix.of_apply, Finset.mul_sum,
    exp_sum, ← Complex.coe_smul, smul_eq_mul, Complex.ofReal_prod, Finset.prod_mul_distrib]

theorem projection_tensor (p : ProjectionFamily P) (n : ℕ) :
    ProjectionFamily (fun f : Fin n → U => jdInitialWord (fun j => P (f j))) := by
  constructor
  · intro f
    simp only [jdInitial_word_star, p.herm]
  · intro f
    simp only [jdInitial_word_mul, p.idem]
  · intro f g ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    rw [jdInitial_word_mul]
    ext a b : 1
    rw [jdInitialWord,Matrix.of_apply,Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [p.orth _ _ hi, Matrix.zero_apply])
  · rw [← atAngle_word_sum,p.total,tensorPowerMat_one]

omit [DecidableEq I] in
theorem expo_nonneg (p : ∀ i, 0 ≤ P i) (x : U → ℝ) (s : ℝ) : 0 ≤ expo P x s :=
  Finset.sum_nonneg fun i _ => smul_nonneg (exp_pos _).le (p i)

theorem tensor_control (p : ∀ i, 0 ≤ P i) (src : SourceControl P x h D) (n : ℕ) :
    SourceControl (fun f : Fin n → U => jdInitialWord (fun j => P (f j)))
      (fun f => ∑ j, x (f j)) h (n*D) := by
  obtain ⟨V,fv,R,z,r,up,small⟩ := src
  have rp (i : V) : 0 ≤ R i := (atAngle_proj_pos (r.herm i) (r.idem i)).nonneg
  have lift {A B : Sq I} (ha : 0 ≤ A) (ab : A ≤ B) :
      tensorPowerMat A n ≤ tensorPowerMat B n :=
    Matrix.le_iff.mpr (indexOrder_tensor_mono ha.posSemidef (Matrix.le_iff.mp ab) n)
  refine ⟨Fin n → V,inferInstance,fun f => jdInitialWord (fun j => R (f j)),
    fun f => ∑ j, z (f j),projection_tensor r n,?_,?_⟩
  · rw [expo_tensor,expo_tensor]
    exact lift (expo_nonneg p _ _) up
  · intro s hs sl
    obtain ⟨l,u⟩ := small s hs sl
    have eq : (fun f : Fin n → V => (∑ j, z (f j))-n*D) =
        (fun f => ∑ j, (z (f j)-D)) := by
      funext f
      simp [Finset.sum_sub_distrib]
    unfold Both
    rw [eq,expo_tensor,expo_tensor,expo_tensor R (fun i => z i-D),expo_tensor R (fun i => z i-D)]
    exact ⟨lift (expo_nonneg rp _ _) l,lift (expo_nonneg p _ _) u⟩

theorem source_control_mono {d : ℝ} (src : SourceControl P x h d) (hd : d ≤ D) :
    SourceControl P x h D := by
  obtain ⟨V,fv,R,z,r,up,small⟩ := src
  have rp (i : V) : 0 ≤ R i := (atAngle_proj_pos (r.herm i) (r.idem i)).nonneg
  refine ⟨V,fv,R,z,r,up,?_⟩
  intro s hs sl
  obtain ⟨l,u⟩ := small s hs sl
  constructor
  · exact le_trans (expo_mono rp (fun i => mul_le_mul_of_nonneg_left
      (sub_le_sub_left hd (z i)) hs.le)) l
  · exact u.trans (expo_mono rp (fun i => mul_le_mul_of_nonpos_left
      (sub_le_sub_left hd (z i)) (neg_nonpos.mpr hs.le)))

end WindowBridge
#print axioms WindowBridge.expo_tensor
#print axioms WindowBridge.projection_tensor
#print axioms WindowBridge.expo_nonneg
#print axioms WindowBridge.tensor_control
#print axioms WindowBridge.source_control_mono
