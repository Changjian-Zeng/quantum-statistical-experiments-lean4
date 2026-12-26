import QuantumCommon.JdScreenInput
import QuantumCommon.JdFilter
import QuantumCommon.JdGramData
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2400000
variable {I O E P : Type} {δ : Fin 2 → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
  [Fintype I] [Fintype O] [Fintype E] [Fintype P] [DecidableEq P]

theorem jdSelect_filter [DecidableEq I] {X : Sq I} {K : ℝ} {k l : ℕ}
    (J : Matrix I P ℂ) (hj : Jᴴ * J = 1)
    (hx : IsQuantumState X) (hw : JdWeight X (J * Jᴴ) (K^2))
    (hK : 1 ≤ K) (hk : 0 < k) (hl : k ≤ 4^l) (d : ℕ) :
    let U := jdGramTensor J k
    ∃ T : Sq (Fin k → I), JdWeight (tensorPowerMat X k) T ((9*(K+1))^(2*d*2^l)) ∧
      T * U = U ∧ (1 - Tᴴ*T).PosSemidef ∧
      ∀ x, jdGramSize ((T * jdGramCut U) *ᵥ x) ≤ ((2:ℝ)⁻¹)^d * jdGramSize x := by
  intro U
  have hh : (J * Jᴴ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  have he : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc J Jᴴ J,hj,Matrix.mul_one]
  obtain ⟨T,ht⟩ := jdFilter_tensor hx.1.nonneg hk hl hK hh he hw d
  have hu : tensorPowerMat (J * Jᴴ) k = U * Uᴴ := by
    unfold U
    rw [jdGram_tensor_star,jdGram_tensor_mul]
    rfl
  rw [hu] at ht
  obtain ⟨ha,_,_,_,_,hb,hc,hd⟩ := ht
  refine ⟨T,hd,?_,hb,hc⟩
  have e : U * Uᴴ * U = U := by rw [Matrix.mul_assoc,jdGram_tensor_iso hj,Matrix.mul_one]
  rw [← e,← Matrix.mul_assoc T,ha]

variable {H G : Type} [Fintype H] [Fintype G] [DecidableEq H] [DecidableEq G]
  [DecidableEq I] [DecidableEq O] {Z : Fin 2 → Sq H} {Y : Fin 2 → Sq G}

/-- Single-copy data and unfiltered success columns suffice.
All word angles, filters and the joint failure columns are produced internally. -/
theorem jdSelect {n k b l d : ℕ} {ρ K c : ℝ} {B : Fin 2 → Sq O}
    (A : (i : Fin 2) → Matrix I (δ i) ℂ) (X : (i : Fin 2) → Sq (δ i))
    (J : (i : Fin 2) → Matrix (δ i) P ℂ)
    (L : E → Matrix O (Σ i, Fin k → δ i) ℂ)
    (hX : ∀ i, IsQuantumState (X i)) (hB : ∀ i, IsQuantumState (B i))
    (hpre : Exact (fcBlock Z n) (fun i => A i * X i * (A i)ᴴ))
    (hpost : Exact B (fcBlock Y b))
    (hD : ∀ i, (A i)ᴴ * A i = 1) (hj : ∀ i, (J i)ᴴ * J i = 1)
    (hu : ∀ i j, A i * J i = A j * J j) (hρ : 0 ≤ ρ) (ht : ρ < 1)
    (hc : ∀ y, jdGramSize (((jdGramCut (J 0))ᴴ * ((A 0)ᴴ * A 1) * jdGramCut (J 1)) *ᵥ y)
      ≤ ρ * jdGramSize y)
    (hK : 1 ≤ K) (hw : ∀ i, JdWeight (X i) (J i * (J i)ᴴ) (K^2))
    (hk : 0 < k) (hl : k ≤ 4^l) (hd : (((2:ℝ)⁻¹)^d)^2 ≤ (1-ρ)/(3+ρ))
    (hcost : ∀ i, (∑ e, columns (L e) i * tensorPowerMat (X i) k *
      (columns (L e) i)ᴴ) ≤ c • B i) :
    let V := columns (winPsiStack L)
    let U := fun i => jdGramTensor (J i) k
    (∀ i, (1 - (V i)ᴴ * V i).PosSemidef) →
    (∀ i, (V i * U i)ᴴ * (V i * U i) = 1) →
    (∀ i j, V i * U i = V j * U j) →
    JdCompressed Z Y (jdGramRays ((1+ρ)/2)) (k*n) b ((9*(K+1))^(2*d*2^l)*c) := by
  intro V U hv he hs
  obtain ⟨hx,hp,ha,hj',hu',hc'⟩ := jdGram_word_data A X J hX hpre hD hj hu hρ ht.le hc k
  choose T h₁ h₂ h₃ h₄ using fun i =>
    jdSelect_filter (J i) (hj i) (hX i) (hw i) hK hk hl d
  exact jdScreen_compressed (jdGramWordCols A k) (fun i => tensorPowerMat (X i) k)
    L U T hx hB (exact_trans (jdNest Z k n).2 hp) hpost hρ ht hd
    (by positivity) h₁ hcost ha hj' hv he hu' hs h₂ h₃ h₄ hc'

end QuantumCommon
