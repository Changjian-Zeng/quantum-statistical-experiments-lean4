import WordSource
import BlockSupply

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory ConsumerResolvent
open RegularBridge (cutColumn leftSpace basisK cut_embedded)
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2400000

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] {n : ℕ} {P : Matrix (Fin n → I) D ℂ}
    {J : Matrix (PairClass I n) F ℂ} {Z : Sq D}

theorem word_left (hp : Pᴴ * P = 1) (hj : Jᴴ * J = 1)
    (hc : ∀ l, basisK (wordBasis I n) l * J * Jᴴ = P * Pᴴ * basisK (wordBasis I n) l)
    (hz : P * Z * Pᴴ ∈ arcOrbit I n) :
    Z ∈ leftSpace (cutColumn (basisK (wordBasis I n)) P J) ∧
    Zᴴ ∈ leftSpace (cutColumn (basisK (wordBasis I n)) P J) := by
  have act {T : Sq D} (ht : P * T * Pᴴ ∈ arcOrbit I n) :
      T ∈ leftSpace (cutColumn (basisK (wordBasis I n)) P J) := by
    refine cut_embedded (word_ortho I n) ?_ hp hj hc (word_span.mpr ht)
    intro A B ha hb
    exact word_span.mpr ((arcOrbit I n).mul_mem (word_span.mp ha) (word_span.mp hb))
  have adj : (P * Z * Pᴴ)ᴴ ∈ arcOrbit I n := (arcOrbit I n).star_mem' hz
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc] at adj
  exact ⟨act hz, act adj⟩

omit [DecidableEq D] in
theorem rect_orbit (A : Matrix I D ℂ) (T : Sq D) (n : ℕ) :
    rect A n * tensorPowerMat T n * (rect A n)ᴴ ∈ arcOrbit I n := by
  change rect A n * rect T n * (rect A n)ᴴ ∈ arcOrbit I n
  rw [rect_star, rect_mul, rect_mul]
  exact arcOrbit_tensor (A * T * Aᴴ) n

omit [DecidableEq F] in
theorem rebase_orbit {U : Matrix D F ℂ} (hu : U * Uᴴ = 1)
    (hz : P * Z * Pᴴ ∈ arcOrbit I n) :
    (P * U) * (Uᴴ * Z * U) * (P * U)ᴴ ∈ arcOrbit I n := by
  simp only [conjTranspose_mul, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc P U Uᴴ, hu, Matrix.mul_one, Matrix.mul_assoc _ U Uᴴ, hu, Matrix.mul_one]
  exact hz

variable {X : Fin 2 → Sq I}

theorem word_left_chart (hx : ∀ i, IsQuantumState (X i))
    (u : Charts X) (w : Charts (WordFixed.compressed X n))
    (hp : Pᴴ * P = 1) (he : P * Pᴴ = tensorPowerMat (u.H * u.Hᴴ) n)
    (hz : P * Z * Pᴴ ∈ arcOrbit I n) :
    Z ∈ leftSpace (cutColumn (basisK (wordBasis I n)) P w.H) ∧
    Zᴴ ∈ leftSpace (cutColumn (basisK (wordBasis I n)) P w.H) := by
  refine word_left hp w.hi ?_ hz
  intro l
  rw [he, Matrix.mul_assoc _ w.H]
  exact (word_common hx u w l).symm

theorem word_left_tensor (hx : ∀ i, IsQuantumState (X i))
    (u : Charts X) (w : Charts (WordFixed.compressed X n)) (T : Sq u.F) :
    let W := cutColumn (basisK (wordBasis I n)) (rect u.H n) w.H
    tensorPowerMat T n ∈ leftSpace W ∧ (tensorPowerMat T n)ᴴ ∈ leftSpace W := by
  refine word_left_chart hx u w (rect_isometry u.hi n) ?_ (rect_orbit u.H T n)
  rw [rect_star, rect_mul]
  rfl

theorem word_left_rebase (hx : ∀ i, IsQuantumState (X i))
    (u : Charts X) (w : Charts (WordFixed.compressed X n)) (T : Sq u.F)
    {U : Matrix (Fin n → u.F) D ℂ} (hU : Uᴴ * U = 1) (hV : U * Uᴴ = 1) :
    let W := cutColumn (basisK (wordBasis I n)) (rect u.H n * U) w.H
    let Y := Uᴴ * tensorPowerMat T n * U
    Y ∈ leftSpace W ∧ Yᴴ ∈ leftSpace W := by
  refine word_left_chart hx u w ?_ ?_ (rebase_orbit hV (rect_orbit u.H T n))
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rect u.H n)ᴴ,
      rect_isometry u.hi, Matrix.one_mul, hU]
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ U Uᴴ, hV, Matrix.mul_one,
      rect_star, rect_mul]
    rfl

end WordFixed
#print axioms WordFixed.word_left
#print axioms WordFixed.rect_orbit
#print axioms WordFixed.rebase_orbit
#print axioms WordFixed.word_left_chart
#print axioms WordFixed.word_left_tensor
#print axioms WordFixed.word_left_rebase
