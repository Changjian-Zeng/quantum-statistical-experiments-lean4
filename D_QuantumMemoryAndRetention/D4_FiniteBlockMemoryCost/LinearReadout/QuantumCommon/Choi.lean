import QuantumCommon.Core
import Zeros

/-! In finite dimensions a trace-preserving map with positive matrix
amplifications has a Kraus family. Unflattening the columns of the
positive square root of its Choi matrix gives a family with at most
the product of the input and output dimensions many members. -/

namespace QuantumCommon
noncomputable section
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem amplified_entry (k : ℕ) (K : Matrix J I ℂ) (M : QCert.Sq (Fin k × I))
    (a b : Fin k) (i j : J) :
    let L := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K
    (L * M * Lᴴ) (a,i) (b,j) =
      (K * (M.submatrix (Prod.mk a) (Prod.mk b)) * Kᴴ) i j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, apply_ite]

/-- Each finite amplification is a sum of positive conjugations. -/
theorem kraus_channel (Φ : CPTPMap I J) : QCert.channel Φ.toLinearMap := by
  refine ⟨⟨fun _ h => Φ.apply_posSemidef h, Φ.apply_trace⟩, ?_⟩
  intro k M hM
  let L := fun r => (1 : QCert.Sq (Fin k)) ⊗ₖ Φ.kraus r
  have he : Matrix.of (fun i j : Fin k × J =>
      Φ.toLinearMap (M.submatrix (Prod.mk i.1) (Prod.mk j.1)) i.2 j.2) =
      ∑ r, L r * M * (L r)ᴴ := by
    ext ⟨a,i⟩ ⟨b,j⟩
    change (∑ r, Φ.kraus r * M.submatrix (Prod.mk a) (Prod.mk b) * (Φ.kraus r)ᴴ) i j = _
    rw [Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun r _ => (amplified_entry k (Φ.kraus r) M a b i j).symm
  rw [he]
  exact Matrix.posSemidef_sum _ fun r _ => hM.mul_mul_conjTranspose_same (L r)

omit [Fintype I] [Fintype J] [DecidableEq J] in
private theorem entangled_block {k : ℕ} (e : I ≃ Fin k) (a b : I) :
    let v : Fin k × I → ℂ := fun x => if e.symm x.1 = x.2 then 1 else 0
    (vecProj v).submatrix (Prod.mk (e a)) (Prod.mk (e b)) =
      Matrix.single a b 1 := by
  ext i j
  by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [vecProj_apply, ha, hb]

/-- Entry convention: the first index in each pair denotes the input. -/
def choiOnPairs (T : QCert.Sq I →ₗ[ℂ] QCert.Sq J) : QCert.Sq (I × J) :=
  Matrix.of fun x y => T (Matrix.single x.1 y.1 1) x.2 y.2

omit [DecidableEq J] in
theorem channel_choi_psd (T : QCert.Sq I →ₗ[ℂ] QCert.Sq J)
    (ht : QCert.channel T) : (choiOnPairs T).PosSemidef := by
  let e := Fintype.equivFin I
  let v : Fin (Fintype.card I) × I → ℂ := fun x => if e.symm x.1 = x.2 then 1 else 0
  let A := Matrix.of fun i j : Fin (Fintype.card I) × J =>
      T ((vecProj v).submatrix (Prod.mk i.1) (Prod.mk j.1)) i.2 j.2
  have hp : A.PosSemidef := ht.2 _ _ (vecProj_posSemidef v)
  let f := fun x : I × J => (e x.1, x.2)
  have he : choiOnPairs T = A.submatrix f f := by
    ext ⟨a,i⟩ ⟨b,j⟩
    change T (Matrix.single a b 1) i j =
      T ((vecProj v).submatrix (Prod.mk (e a)) (Prod.mk (e b))) i j
    rw [show (vecProj v).submatrix (Prod.mk (e a)) (Prod.mk (e b)) =
      Matrix.single a b 1 from entangled_block e a b]
  rw [he]
  exact hp.submatrix f

omit [Fintype J] [DecidableEq J] in
private theorem units_expand (A : QCert.Sq I) :
    (∑ a : I, ∑ b : I, (A a b) • Matrix.single a b (1 : ℂ)) = A := by
  ext i j
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

omit [Fintype J] [DecidableEq J] in
private theorem sandwich_unit (K : Matrix J I ℂ) (a b : I) (i j : J) :
    (K * Matrix.single a b (1 : ℂ) * Kᴴ) i j = K i a * star (K j b) := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite, ite_mul]

omit [Fintype J] [DecidableEq J] in
private theorem unit_trace_entry (A : QCert.Sq I) (a b : I) :
    (A * Matrix.single b a (1 : ℂ)).trace = A a b := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite]

private theorem trace_normalization (Φ : CPMap I J)
    (ht : ∀ A, (Φ.apply A).trace = A.trace) : Φ.krausSum = 1 := by
  ext a b
  rw [← unit_trace_entry Φ.krausSum a b, ← unit_trace_entry (1 : QCert.Sq I) a b]
  rw [← Φ.apply_trace, ht, Matrix.one_mul]

/-- Choi positivity and preservation of the trace suffice for a physical
channel, with a quantitative bound on the number of Kraus operators. -/
theorem kraus_of_choi_psd (T : QCert.Sq I →ₗ[ℂ] QCert.Sq J)
    (ht : ∀ A, (T A).trace = A.trace) (hc : (choiOnPairs T).PosSemidef) :
    ∃ Φ : CPTPMap I J, Φ.krausLen = Fintype.card (I × J) ∧
      ∀ A, Φ.apply A = T A := by
  let V := CFC.sqrt (choiOnPairs T)
  have hv : V.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hvv : V * Vᴴ = choiOnPairs T := by
    rw [hv.eq]
    exact CFC.sqrt_mul_sqrt_self _ hc.nonneg
  let e := Fintype.equivFin (I × J)
  let K : Fin (Fintype.card (I × J)) → Matrix J I ℂ :=
    fun r => Matrix.of fun j i => V (i,j) (e.symm r)
  let Φ : CPMap I J := ⟨Fintype.card (I × J),K⟩
  have hunit : ∀ a b : I, Φ.toLinearMap (Matrix.single a b 1) =
      T (Matrix.single a b 1) := by
    intro a b
    ext i j
    change (∑ r, K r * Matrix.single a b (1 : ℂ) * (K r)ᴴ) i j = (choiOnPairs T) (a,i) (b,j)
    rw [Matrix.sum_apply, ← e.sum_comp, ← hvv, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro x _
    rw [sandwich_unit]
    simp only [K, of_apply, Equiv.symm_apply_apply, Matrix.conjTranspose_apply]
  have happly : ∀ A, Φ.toLinearMap A = T A := by
    intro A
    rw [← units_expand A]
    simp only [map_sum, map_smul, hunit]
  have hnorm : Φ.krausSum = 1 := by
    apply trace_normalization
    intro A
    change (Φ.toLinearMap A).trace = _
    rw [happly, ht]
  exact ⟨⟨Φ, hnorm⟩, rfl, happly⟩

/-- The same Kraus family realises the complete action on every input. -/
theorem channel_iff_kraus (T : QCert.Sq I →ₗ[ℂ] QCert.Sq J) :
    QCert.channel T ↔ ∃ Φ : CPTPMap I J, ∀ A, Φ.apply A = T A := by
  constructor
  · intro ht
    obtain ⟨Φ, _, hΦ⟩ := kraus_of_choi_psd T ht.1.2 (channel_choi_psd T ht)
    exact ⟨Φ, hΦ⟩
  · rintro ⟨Φ, hΦ⟩
    have he : Φ.toLinearMap = T := LinearMap.ext hΦ
    rw [← he]
    exact kraus_channel Φ

/-- A single positive matrix test together with trace preservation is
equivalent to all finite amplifications and trace preservation. -/
theorem channel_iff_choi (T : QCert.Sq I →ₗ[ℂ] QCert.Sq J) :
    QCert.channel T ↔ (∀ A, (T A).trace = A.trace) ∧ (choiOnPairs T).PosSemidef := by
  constructor
  · intro ht
    exact ⟨ht.1.2, channel_choi_psd T ht⟩
  · rintro ⟨htr, hc⟩
    obtain ⟨Φ, _, hΦ⟩ := kraus_of_choi_psd T htr hc
    exact (channel_iff_kraus T).mpr ⟨Φ, hΦ⟩

end
end QuantumCommon
