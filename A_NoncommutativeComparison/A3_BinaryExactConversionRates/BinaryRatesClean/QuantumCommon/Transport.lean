import BlockDiagMemory.Basic
import ZeroInterDuality.Basic
import CatalystCenterPetz.Basic

/-!
# Exact conversions under changes of indexing

The same family of Kraus matrices, reindexed once on input and output,
serves all rows. No assumption of invertibility, validity of the input rows,
or positivity of dimensions is needed for this transport.
-/

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

section Transport

variable {I J I' J' H : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']

/-- Change input and output coordinates of one physical channel. -/
def relabel (e : I' ≃ I) (f : J' ≃ J) (Φ : CPTPMap I J) : CPTPMap I' J' where
  krausLen := Φ.krausLen
  kraus := fun k => (Φ.kraus k).submatrix f e
  trace_preserving := by
    simp only [conjTranspose_submatrix, submatrix_mul_equiv]
    have h := congrArg (fun M : Matrix I I ℂ => M.submatrix e e) Φ.trace_preserving
    rw [submatrix_one_equiv] at h
    rw [← h]
    ext i j
    simp only [Matrix.sum_apply, submatrix_apply]

theorem relabel_apply (e : I' ≃ I) (f : J' ≃ J) (Φ : CPTPMap I J) (A : Matrix I I ℂ) :
    (relabel e f Φ).apply (A.submatrix e e) = (Φ.apply A).submatrix f f := by
  simp only [CPTPMap.apply, CPMap.apply, relabel, conjTranspose_submatrix, submatrix_mul_equiv]
  ext i j
  simp only [Matrix.sum_apply, submatrix_apply]
  rfl

omit [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I'] in
private theorem undo (e : I' ≃ I) (A : Matrix I I ℂ) :
    (A.submatrix e e).submatrix e.symm e.symm = A := by
  ext i j
  simp

/-- Existence of a single channel is invariant under independent bijections on
the source and target bases. -/
theorem common_relabel_iff (e : I' ≃ I) (f : J' ≃ J)
    (X : H → Matrix I I ℂ) (Y : H → Matrix J J ℂ) :
    (∃ Φ : CPTPMap I J, ∀ i, Φ.apply (X i) = Y i) ↔
    ∃ Ψ : CPTPMap I' J', ∀ i, Ψ.apply ((X i).submatrix e e) = (Y i).submatrix f f := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact ⟨relabel e f Φ, fun i => by rw [relabel_apply, hΦ i]⟩
  · rintro ⟨Ψ, hΨ⟩
    refine ⟨relabel e.symm f.symm Ψ, fun i => ?_⟩
    have h := relabel_apply e.symm f.symm Ψ ((X i).submatrix e e)
    rwa [undo, hΨ i, undo] at h

end Transport

/-- Pack a word by adjoining its last letter with the same product equivalence
as the two recursive finite-index tensor powers. -/
def wordIndex (d : ℕ) : (n : ℕ) → (Fin n → Fin d) ≃ Fin (d ^ n)
  | 0 => (show (Fin 0 → Fin d) ≃ Fin 1 from Equiv.ofUnique _ _)
  | n + 1 =>
    ((Fin.snocEquiv (fun _ : Fin (n + 1) => Fin d)).symm.trans (Equiv.prodComm _ _)).trans
      ((Equiv.prodCongr (wordIndex d n) (Equiv.refl (Fin d))).trans finProdFinEquiv)

private theorem last_pair {d n : ℕ} (w : Fin (n+1) → Fin d) :
    finProdFinEquiv.symm (wordIndex d (n+1) w) =
      (wordIndex d n (fun i => w i.castSucc), w (Fin.last n)) := by
  exact finProdFinEquiv.symm_apply_apply
    (wordIndex d n (fun i => w i.castSucc), w (Fin.last n))

theorem zero_power_word {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    (ZeroInterDuality.matTensorPow A n).submatrix (wordIndex d n) (wordIndex d n) =
      tensorPowerMat A n := by
  induction n with
  | zero =>
    rw [ZeroInterDuality.matTensorPow, submatrix_one_equiv]
    ext x y
    simp [tensorPowerMat_apply, Matrix.one_apply, Subsingleton.elim x y]
  | succ n ih =>
    ext x y
    have h := congrArg (fun M => M (fun i : Fin n => x i.castSucc)
      (fun i : Fin n => y i.castSucc)) ih
    simp only [submatrix_apply, tensorPowerMat_apply] at h
    rw [submatrix_apply, ZeroInterDuality.matTensorPow, tensorPowerMat_apply,
      Fin.prod_univ_castSucc]
    change ZeroInterDuality.matTensorPow A n
        (finProdFinEquiv.symm (wordIndex d (n+1) x)).1
        (finProdFinEquiv.symm (wordIndex d (n+1) y)).1 *
        A (finProdFinEquiv.symm (wordIndex d (n+1) x)).2
          (finProdFinEquiv.symm (wordIndex d (n+1) y)).2 = _
    simp only [last_pair, h]

theorem center_power_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    CatalystCenterPetz.matTensorPow A n = ZeroInterDuality.matTensorPow A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CatalystCenterPetz.matTensorPow, ZeroInterDuality.matTensorPow, ih]
    rfl

/-- Conversion in the finite-index zero-intersection library agrees with
conversion in word coordinates for arbitrary rows and block lengths. -/
theorem zero_block_iff {h a b : ℕ} (X : ZeroInterDuality.Experiment h a)
    (Y : ZeroInterDuality.Experiment h b) (n m : ℕ) :
    ZeroInterDuality.ExactConvertible (ZeroInterDuality.expTensorPow X n)
      (ZeroInterDuality.expTensorPow Y m) ↔
    ∃ Φ : BlockDiagMemory.CPTPMap (Fin n → Fin a) (Fin m → Fin b),
      ∀ i, Φ.apply (BlockDiagMemory.tensorPowerMat (X i) n) =
        BlockDiagMemory.tensorPowerMat (Y i) m := by
  have htr := common_relabel_iff (wordIndex a n) (wordIndex b m)
    (ZeroInterDuality.expTensorPow X n) (ZeroInterDuality.expTensorPow Y m)
  simp only [ZeroInterDuality.expTensorPow, zero_power_word] at htr
  refine Iff.trans ?_ htr
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact ⟨{ krausLen := Φ.r, kraus := Φ.K, trace_preserving := Φ.trace_preserving }, hΦ⟩
  · rintro ⟨Φ, hΦ⟩
    exact ⟨⟨Φ.krausLen, Φ.kraus, Φ.trace_preserving⟩, hΦ⟩

/-- The same statement for the catalyst-center library, without changing rows
or moving the channel quantifier inside the family. -/
theorem center_block_iff {h a b : ℕ} (X : CatalystCenterPetz.Experiment h a)
    (Y : CatalystCenterPetz.Experiment h b) (n m : ℕ) :
    CatalystCenterPetz.ExactConvertible (CatalystCenterPetz.expTensorPow X n)
      (CatalystCenterPetz.expTensorPow Y m) ↔
    ∃ Φ : BlockDiagMemory.CPTPMap (Fin n → Fin a) (Fin m → Fin b),
      ∀ i, Φ.apply (BlockDiagMemory.tensorPowerMat (X i) n) =
        BlockDiagMemory.tensorPowerMat (Y i) m := by
  rw [← zero_block_iff X Y n m]
  simp only [CatalystCenterPetz.ExactConvertible, CatalystCenterPetz.expTensorPow,
    center_power_zero, ZeroInterDuality.ExactConvertible, ZeroInterDuality.expTensorPow]
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact ⟨⟨Φ.r, Φ.K, Φ.trace_preserving⟩, hΦ⟩
  · rintro ⟨Φ, hΦ⟩
    exact ⟨⟨Φ.r, Φ.K, Φ.trace_preserving⟩, hΦ⟩

end QuantumCommon
