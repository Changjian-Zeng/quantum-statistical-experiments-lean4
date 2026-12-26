import QuantumCommon.JdScreen
import QuantumCommon.JdCompress
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2400000
variable {I O E P : Type} {δ : Fin 2 → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
  [Fintype I] [Fintype O] [Fintype E] [Fintype P] [DecidableEq P]

variable {H G : Type} [Fintype H] [Fintype G] [DecidableEq H] [DecidableEq G]
  [DecidableEq I] [DecidableEq O] {Z : Fin 2 → Sq H} {Y : Fin 2 → Sq G}

theorem jdScreen_compressed {n b : ℕ} {ρ ξ c d : ℝ} {B : Fin 2 → Sq O}
    (A : Matrix I (Σ i, δ i) ℂ) (X : (i : Fin 2) → Sq (δ i))
    (L : E → Matrix O (Σ i, δ i) ℂ) (J : (i : Fin 2) → Matrix (δ i) P ℂ)
    (T : (i : Fin 2) → Sq (δ i))
    (hX : ∀ i, IsQuantumState (X i)) (hB : ∀ i, IsQuantumState (B i))
    (hpre : Exact (fcBlock Z n) (fun i => columns A i * X i * (columns A i)ᴴ))
    (hpost : Exact B (fcBlock Y b))
    (hρ : 0 ≤ ρ) (hu : ρ < 1) (hξ : ξ ^ 2 ≤ (1-ρ) / (3+ρ))
    (hd : 0 ≤ d) (hw : ∀ i, JdWeight (X i) (T i) d)
    (hcost : ∀ i, (∑ e, columns (L e) i * X i * (columns (L e) i)ᴴ) ≤ c • B i) :
    let D := columns A
    let K := columns (winPsiStack L)
    let Q := fun i => jdGramCut (J i)
    (∀ i, (D i)ᴴ * D i = 1) →
    (∀ i, (J i)ᴴ * J i = 1) →
    (∀ i, (1 - (K i)ᴴ * K i).PosSemidef) →
    (∀ i, (K i * J i)ᴴ * (K i * J i) = 1) →
    (∀ i j, D i * J i = D j * J j) →
    (∀ i j, K i * J i = K j * J j) →
    (∀ i, T i * J i = J i) →
    (∀ i, (1 - (T i)ᴴ * T i).PosSemidef) →
    (∀ i x, jdGramSize ((T i * Q i) *ᵥ x) ≤ ξ * jdGramSize x) →
    (∀ y, jdGramSize (((Q 0)ᴴ * ((D 0)ᴴ * D 1) * Q 1) *ᵥ y) ≤ ρ * jdGramSize y) →
    JdCompressed Z Y (jdGramRays ((1+ρ)/2)) n b (d*c) := by
  intro D K Q hD hj hl hk he hv ht hs hq hy
  let S := fun i => ∑ e, (columns (L e) i * T i) * X i * (columns (L e) i * T i)ᴴ
  refine ⟨I,O,_,_,_,_,_,B,S,?_,hB,hpre,hpost,?_,?_⟩
  · intro i
    refine ⟨(hX i).1.mul_mul_conjTranspose_same _,?_⟩
    unfold D at hD
    rw [trace_mul_comm,← Matrix.mul_assoc,hD,Matrix.one_mul,(hX i).2]
  · have hjt i : (columns (winPsiStack (jdScreenCols L T)) i) * J i = K i * J i := by
      rw [jdScreen_stack,Matrix.mul_assoc,ht]
    refine jdGram_geometry A X (jdScreenCols L T) J (fun i => (hX i).1) (fun _ => rfl)
      (fun _ => rfl) hρ hξ (jdGram_rays hρ hu).2.1 hD hj ?_ ?_ he ?_ ?_ hy
    · intro i
      rw [jdScreen_stack]
      exact jdScreen_mul (hl i) (hs i)
    · intro i
      rw [hjt]
      exact hk i
    · intro i j
      rw [hjt,hjt]
      exact hv i j
    · intro i x
      rw [jdScreen_stack,Matrix.mul_assoc,← mulVec_mulVec]
      exact (jdScreen_norm (hl i) _).trans (hq i x)
  · exact fun i => jdScreen_weight (fun e => columns (L e) i) hd (hcost i) (hw i)

end QuantumCommon
