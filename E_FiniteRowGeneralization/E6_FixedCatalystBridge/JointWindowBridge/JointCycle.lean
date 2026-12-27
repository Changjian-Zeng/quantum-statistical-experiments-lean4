import Delivery
import ZeroInterDuality.ZeroInterRateAndCyclicCatalyst

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory QuantumCommon
open scoped Kronecker ComplexOrder MatrixOrder
variable {h d f q : ℕ}
set_option maxHeartbeats 1200000

private def cycleIndex (d : ℕ) : (n : ℕ) → (Fin n → Fin d) ≃ Fin (d ^ n)
  | 0 => (show (Fin 0 → Fin d) ≃ Fin 1 from Equiv.ofUnique _ _)
  | n + 1 =>
    ((Fin.snocEquiv (fun _ : Fin (n + 1) => Fin d)).symm.trans (Equiv.prodComm _ _)).trans
      ((Equiv.prodCongr (cycleIndex d n) (Equiv.refl (Fin d))).trans finProdFinEquiv)

private theorem cycle_index_last {n : ℕ} (w : Fin (n+1) → Fin d) :
    finProdFinEquiv.symm (cycleIndex d (n+1) w) =
      (cycleIndex d n (fun i => w i.castSucc), w (Fin.last n)) := by
  exact finProdFinEquiv.symm_apply_apply
    (cycleIndex d n (fun i => w i.castSucc), w (Fin.last n))

private theorem cycle_index_power (A : Space d) (n : ℕ) :
    (ZeroInterDuality.matTensorPow A n).submatrix (cycleIndex d n) (cycleIndex d n) =
      tensorPowerMat A n := by
  induction n with
  | zero =>
    rw [ZeroInterDuality.matTensorPow, submatrix_one_equiv]
    ext x y
    simp [tensorPowerMat_apply, Matrix.one_apply, Subsingleton.elim x y]
  | succ n ih =>
    ext x y
    have e := congrArg (fun M => M (fun i : Fin n => x i.castSucc)
      (fun i : Fin n => y i.castSucc)) ih
    simp only [submatrix_apply, tensorPowerMat_apply] at e
    rw [submatrix_apply, ZeroInterDuality.matTensorPow, tensorPowerMat_apply,
      Fin.prod_univ_castSucc]
    change ZeroInterDuality.matTensorPow A n
        (finProdFinEquiv.symm (cycleIndex d (n+1) x)).1
        (finProdFinEquiv.symm (cycleIndex d (n+1) y)).1 *
        A (finProdFinEquiv.symm (cycleIndex d (n+1) x)).2
          (finProdFinEquiv.symm (cycleIndex d (n+1) y)).2 = _
    simp only [cycle_index_last, e]

private theorem cycle_tensor (A : Space d) (B : Space f) :
    (ZeroInterDuality.matTensor A B).submatrix finProdFinEquiv finProdFinEquiv = A ⊗ₖ B := by
  ext ⟨i,j⟩ ⟨u,v⟩
  simp only [ZeroInterDuality.matTensor,submatrix_apply,Matrix.of_apply,
    Equiv.symm_apply_apply,kronecker_apply]

private theorem cycle_relabel {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {A : Matrix I I ℂ} (hA : IsFaithfulState A) (e : J ≃ I) :
    IsFaithfulState (A.submatrix e e) :=
  ⟨hA.1.submatrix e.injective,(e.sum_comp (fun i => A i i)).trans hA.2⟩

private theorem cycle_power_state {A : Space d} (hA : IsFaithfulState A) (n : ℕ) :
    IsFaithfulState (ZeroInterDuality.matTensorPow A n) := by
  have hs := tensorPowerMat_isFaithfulState hA n
  rw [← cycle_index_power] at hs
  have hs' := cycle_relabel hs (cycleIndex d n).symm
  have he : ∀ M : Space (d ^ n),
      (M.submatrix (cycleIndex d n) (cycleIndex d n)).submatrix
        (cycleIndex d n).symm (cycleIndex d n).symm = M := by
    intro M
    ext x y
    simp
  rwa [he] at hs'

private theorem cycle_tensor_state {A : Space d} {B : Space f}
    (ha : IsFaithfulState A) (hb : IsFaithfulState B) :
    IsFaithfulState (ZeroInterDuality.matTensor A B) := by
  have h : IsFaithfulState (A ⊗ₖ B) :=
    ⟨ha.1.kronecker hb.1,by rw [trace_kronecker,ha.2,hb.2,one_mul]⟩
  exact cycle_relabel h finProdFinEquiv.symm

open ZeroInterDuality in
private theorem cycle_sum_pos {D : Fin q → ℕ} {M : ∀ j, Space (D j)}
    (hm : ∀ j, (M j).PosDef) : (directSumMat D M).PosDef := by
  have hs : (directSumMat D M).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ => (hm j).posSemidef.mul_mul_conjTranspose_same _
  choose L hL using fun j => (hm j).isUnit.exists_left_inv
  have he : directSumMat D L * directSumMat D M = 1 := by
    rw [directSumMat_mul,directSumMat]
    simp only [hL,Matrix.mul_one]
    exact sum_blockIso_mul_conjTranspose D
  rw [hs.posDef_iff_mulVec_injective]
  intro x y hxy
  have heq := congrArg (directSumMat D L).mulVec hxy
  simpa [Matrix.mulVec_mulVec,he] using heq

open ZeroInterDuality in
theorem faithful_cycle_state {A : Fin h → Space d} {B : Fin h → Space f}
    (ha : ∀ i, BlockDiagMemory.IsFaithfulState (A i))
    (hb : ∀ i, BlockDiagMemory.IsFaithfulState (B i)) (hq : 0 < q) (i : Fin h) :
    BlockDiagMemory.IsFaithfulState (cyclicShiftCatalyst A B q i) := by
  have hs (j : Fin q) : BlockDiagMemory.IsFaithfulState (cyclicSlotState A B q i j) :=
    cycle_tensor_state (cycle_power_state (ha i) _) (cycle_power_state (hb i) _)
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hp : (0 : ℂ) < ((1 / (q : ℝ) : ℝ) : ℂ) :=
    Complex.pos_iff.mpr ⟨one_div_pos.mpr hq',rfl⟩
  unfold cyclicShiftCatalyst
  refine ⟨(cycle_sum_pos (fun j => (hs j).1)).smul hp,?_⟩
  rw [trace_smul,trace_directSumMat]
  simp_rw [(hs _).2]
  simp [hq.ne']

theorem faithful_cycle_fin {A : Fin h → Space d} {B : Fin h → Space f}
    (ha : ∀ i, IsFaithfulState (A i)) (hb : ∀ i, IsFaithfulState (B i))
    (hq : 0 < q) (e : Exact (copies A q) (copies B q)) :
    ∃ C : Fin h → Space (ZeroInterDuality.cyclicCatalystDim d f q),
      (∀ i, IsFaithfulState (C i)) ∧ Exact (fun i => A i ⊗ₖ C i) (fun i => B i ⊗ₖ C i) := by
  let C := ZeroInterDuality.cyclicShiftCatalyst A B q
  refine ⟨C,faithful_cycle_state ha hb hq,?_⟩
  have hp := common_relabel_iff (cycleIndex d q) (cycleIndex f q)
    (ZeroInterDuality.expTensorPow A q) (ZeroInterDuality.expTensorPow B q)
  simp only [ZeroInterDuality.expTensorPow,cycle_index_power] at hp
  obtain ⟨Φ,hΦ⟩ := hp.mpr e
  let Ψ : ZeroInterDuality.CPTPMap (d^q) (f^q) := ⟨Φ.krausLen,Φ.kraus,Φ.trace_preserving⟩
  let Z := ZeroInterDuality.cyclicShiftCPTP hq Ψ
  have hc := common_relabel_iff (finProdFinEquiv (m := d)
    (n := ZeroInterDuality.cyclicCatalystDim d f q)) (finProdFinEquiv (m := f)
    (n := ZeroInterDuality.cyclicCatalystDim d f q))
    (ZeroInterDuality.expTensor A C) (ZeroInterDuality.expTensor B C)
  simp only [ZeroInterDuality.expTensor,cycle_tensor] at hc
  exact hc.mp ⟨{ krausLen := Z.r, kraus := Z.K, trace_preserving := Z.trace_preserving },
    ZeroInterDuality.cyclicShiftCPTP_apply (X := A) (Y := B) hq Ψ hΦ⟩

theorem faithful_cycle {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Fin h → Matrix I I ℂ} {B : Fin h → Matrix J J ℂ}
    (ha : ∀ i, IsFaithfulState (A i)) (hb : ∀ i, IsFaithfulState (B i)) (hq : 0 < q)
    (e : Exact (fun i => tensorPowerMat (A i) q) (fun i => tensorPowerMat (B i) q)) :
    ∃ f, ∃ C : Fin h → Space f, (∀ i, IsFaithfulState (C i)) ∧
      Exact (fun i => A i ⊗ₖ C i) (fun i => B i ⊗ₖ C i) := by
  let a := (Fintype.equivFin I).symm
  let b := (Fintype.equivFin J).symm
  let u := Equiv.arrowCongr (Equiv.refl (Fin q)) a
  let v := Equiv.arrowCongr (Equiv.refl (Fin q)) b
  have he := (common_relabel_iff u v (fun i => tensorPowerMat (A i) q)
    (fun i => tensorPowerMat (B i) q)).mp e
  obtain ⟨C,hC,hE⟩ := faithful_cycle_fin (fun i => cycle_relabel (ha i) a)
    (fun i => cycle_relabel (hb i) b) hq he
  refine ⟨_,C,hC,?_⟩
  exact (common_relabel_iff (a.prodCongr (Equiv.refl _)) (b.prodCongr (Equiv.refl _))
    (fun i => A i ⊗ₖ C i) (fun i => B i ⊗ₖ C i)).mpr hE

end LieMemory
