import QuantumCommon.JdGramGeometry

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert
open scoped Kronecker

variable {D H : Type} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]

omit [Fintype D] [Fintype H] in
theorem jdGram_kron {P X : Sq D} {Q Y : Sq H} {c : ℝ}
    (hc : 0 ≤ c) (hp : P.PosSemidef) (hu : (1-P).PosSemidef)
    (hy : Y.PosSemidef) (hv : (1-Y).PosSemidef)
    (ha : ((c:ℂ) • (1 : Sq D) + ((1-c:ℝ):ℂ) • P - X).PosSemidef)
    (hb : ((c:ℂ) • (1 : Sq H) + ((1-c:ℝ):ℂ) • Q - Y).PosSemidef) :
    ((c:ℂ) • (1 : Sq (D × H)) + ((1-c:ℝ):ℂ) • (P ⊗ₖ Q) - X ⊗ₖ Y).PosSemidef := by
  have h := ((ha.kronecker hy).add (hp.kronecker hb)).add
    ((hu.kronecker hv).smul (show 0 ≤ (c:ℂ) by exact_mod_cast hc))
  convert h using 1
  rw [show (1 : Sq (D × H)) = (1 : Sq D) ⊗ₖ (1 : Sq H) by rw [one_kronecker_one]]
  ext ⟨a,b⟩ ⟨x,y⟩ : 1
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

omit [Fintype D] [DecidableEq D] in
def jdGramSplit (n : ℕ) (x : Fin (n+1) → D) : (Fin n → D) × D :=
  (fun k => x k.castSucc, x (Fin.last n))

omit [Fintype D] [DecidableEq D] in
theorem jdGram_succ (X : Sq D) (n : ℕ) :
    (tensorPowerMat X n ⊗ₖ X).submatrix (jdGramSplit n) (jdGramSplit n) =
      tensorPowerMat X (n+1) := by
  ext x y : 1
  rw [tensorPowerMat_apply, Fin.prod_univ_castSucc]
  rfl

omit [Fintype D] in
theorem jdGram_zero (X : Sq D) : tensorPowerMat X 0 = 1 := by
  ext x y : 1
  simp [tensorPowerMat_apply, Matrix.one_apply, Subsingleton.elim x y]

omit [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H] in
theorem jdGram_slice_sub (A B : Sq D) (f : H → D) :
    (A-B).submatrix f f = A.submatrix f f - B.submatrix f f := rfl

omit [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H] in
theorem jdGram_slice_add (A B : Sq D) (f : H → D) :
    (A+B).submatrix f f = A.submatrix f f + B.submatrix f f := rfl

omit [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H] in
theorem jdGram_slice_smul (a : ℂ) (A : Sq D) (f : H → D) :
    (a • A).submatrix f f = a • A.submatrix f f := rfl

omit [Fintype D] in
theorem jdGram_effect {P : Sq D} (hp : P.PosSemidef) (hu : (1-P).PosSemidef) (n : ℕ) :
    (1 - tensorPowerMat P n).PosSemidef := by
  induction n with
  | zero => rw [jdGram_zero, sub_self]; exact PosSemidef.zero
  | succ n ih =>
    have h := (ih.kronecker hp).add ((PosSemidef.one : (1 : Sq (Fin n → D)).PosSemidef).kronecker hu)
    have e : (1 - tensorPowerMat P n) ⊗ₖ P + (1 : Sq (Fin n → D)) ⊗ₖ (1-P) =
        (tensorPowerMat (1 : Sq D) n ⊗ₖ (1 : Sq D)) - tensorPowerMat P n ⊗ₖ P := by
      rw [tensorPowerMat_one]
      ext a b : 1
      simp only [Matrix.add_apply, Matrix.sub_apply, kroneckerMap_apply]
      ring
    rw [e] at h
    have r := h.submatrix (jdGramSplit n)
    rw [jdGram_slice_sub, jdGram_succ, jdGram_succ, tensorPowerMat_one] at r
    exact r

/-- The same constant works at every word length, even when P is only an effect. -/
theorem jdGram_power {P X : Sq D} {c : ℝ} (hc : 0 ≤ c)
    (hp : P.PosSemidef) (hu : (1-P).PosSemidef)
    (hx : X.PosSemidef) (hv : (1-X).PosSemidef)
    (ha : ((c:ℂ) • (1 : Sq D) + ((1-c:ℝ):ℂ) • P - X).PosSemidef) (n : ℕ) :
    ((c:ℂ) • (1 : Sq (Fin n → D)) + ((1-c:ℝ):ℂ) • tensorPowerMat P n -
      tensorPowerMat X n).PosSemidef := by
  induction n with
  | zero =>
    rw [jdGram_zero, jdGram_zero, ← add_smul, ← Complex.ofReal_add,
      add_sub_cancel, Complex.ofReal_one, one_smul, sub_self]
    exact PosSemidef.zero
  | succ n ih =>
    have h := jdGram_kron hc (tensorPowerMat_posSemidef hp n) (jdGram_effect hp hu n)
      hx hv ih ha
    have e : (1 : Sq ((Fin n → D) × D)) = tensorPowerMat (1 : Sq D) n ⊗ₖ (1 : Sq D) := by
      rw [tensorPowerMat_one, one_kronecker_one]
    rw [e] at h
    have r := h.submatrix (jdGramSplit n)
    rw [jdGram_slice_sub, jdGram_slice_add, jdGram_slice_smul, jdGram_slice_smul, jdGram_succ,
      jdGram_succ, jdGram_succ, tensorPowerMat_one] at r
    exact r

end QuantumCommon
