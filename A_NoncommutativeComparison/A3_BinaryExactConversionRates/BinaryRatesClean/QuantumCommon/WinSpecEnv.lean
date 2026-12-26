import QuantumCommon.WinSpecScreen

/-! Group environment copies of each output eigenvalue before passing to
the spectral basis selected for the dilated operator. -/

noncomputable section
namespace QuantumCommon
open Matrix Finset QCert
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {H D E I : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] {A : Sq H} {B : Sq D}
    {J : Matrix H I ℂ} {V : Matrix (D × E) I ℂ}

def winSpecQ (hB : B.PosDef) (V : Matrix (D × E) I ℂ) (j : D) : Sq I :=
  ∑ e, binEffects (((hB.1.eigenvectorUnitary : Sq D)ᴴ ⊗ₖ (1 : Sq E)) * V) (j,e)

theorem winSpecQ_psd (hB : B.PosDef) (V : Matrix (D × E) I ℂ) (j : D) :
    (winSpecQ hB V j).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => binEffects_psd _ _

theorem winSpecQ_iso (hB : B.PosDef) :
    let Q := (hB.1.eigenvectorUnitary : Sq D)ᴴ ⊗ₖ (1 : Sq E)
    Qᴴ * Q = 1 := by
  have hu : (hB.1.eigenvectorUnitary : Sq D) * (hB.1.eigenvectorUnitary : Sq D)ᴴ = 1 :=
    Unitary.coe_mul_star_self _
  dsimp only
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_conjTranspose, hu,
    conjTranspose_one, Matrix.one_mul, one_kronecker_one]

theorem winSpecQ_sum [DecidableEq I] (hB : B.PosDef) (hV : Vᴴ * V = 1) :
    ∑ j, winSpecQ hB V j = 1 := by
  let Q := (hB.1.eigenvectorUnitary : Sq D)ᴴ ⊗ₖ (1 : Sq E)
  have hu : Qᴴ * Q = 1 := winSpecQ_iso hB
  have h := binEffects_sum (Q * V)
  rw [Fintype.sum_prod_type,conjTranspose_mul,Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ,
    hu,Matrix.one_mul,hV] at h
  exact h

theorem winSpecQ_eval (hB : B.PosDef) (V : Matrix (D × E) I ℂ) (f : D → ℝ) :
    binEval (winSpecQ hB V) f =
      binEval (binEffects (((hB.1.eigenvectorUnitary : Sq D)ᴴ ⊗ₖ (1 : Sq E)) * V))
        (fun p => f p.1) := by
  simp only [binEval, winSpecQ, Fintype.sum_prod_type, smul_sum]

theorem winSpecQ_basis (hB : B.PosDef) :
    realDiag hB.1.eigenvalues * (hB.1.eigenvectorUnitary : Sq D)ᴴ =
      (hB.1.eigenvectorUnitary : Sq D)ᴴ * B := by
  let U : Sq D := hB.1.eigenvectorUnitary
  have he : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  symm
  calc
    _ = Uᴴ * (U * realDiag hB.1.eigenvalues * Uᴴ) :=
      congrArg (fun M => Uᴴ * M) (spec_eq hB.1)
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.one_mul]

theorem winSpecQ_dilate (hB : B.PosDef) (d : ℝ) :
    let Q := (hB.1.eigenvectorUnitary : Sq D)ᴴ ⊗ₖ (1 : Sq E)
    realDiag (fun p : D × E => d * hB.1.eigenvalues p.1) * Q =
      Q * ((d:ℂ) • (B ⊗ₖ (1 : Sq E))) := by
  dsimp only
  rw [Matrix.mul_smul, ← mul_kronecker_mul, Matrix.one_mul, ← winSpecQ_basis hB]
  ext p q : 1
  simp only [realDiag, diagonal_mul, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, mul_assoc]

theorem winSpec_env {d r : ℝ} {a : H → ℕ} {b : D → ℕ} {K : ℕ}
    (hA : A.PosDef) (hB : B.PosDef) (hd : 0 < d) (hr : 0 < r)
    (ha : ∀ i, a i ≤ K) (hb : ∀ j, b j ≤ K)
    (hx : ∀ i, 2^a i * r ≤ (hA.1.eigenvalues i)⁻¹)
    (hy : ∀ j, (d * hB.1.eigenvalues j)⁻¹ ≤ 2^b j * r)
    (hi : BinInterval (binEffects ((hA.1.eigenvectorUnitary : Sq H)ᴴ * J))
      (winSpecQ hB V) a b) :
    BinScreen A ((d:ℂ) • (B ⊗ₖ (1 : Sq E))) J V K := by
  have hR : ((d:ℂ) • (B ⊗ₖ (1 : Sq E))).PosDef :=
    (hB.kronecker PosDef.one).smul (show (0:ℂ) < (d:ℂ) by exact_mod_cast hd)
  have hu : ((hA.1.eigenvectorUnitary : Sq H)ᴴ)ᴴ * (hA.1.eigenvectorUnitary : Sq H)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact Unitary.coe_mul_star_self _
  apply winSpec_embedded (b := fun p : D × E => b p.1) hA hR hu (winSpecQ_iso hB)
    (winSpecQ_basis hA) (winSpecQ_dilate hB d) hr ha (fun p => hb p.1) hx (fun p => hy p.1)
  intro z hz hz'
  have h := hi z hz hz'
  rw [winSpecQ_eval] at h
  exact h

end QuantumCommon
