import QuantumCommon.BinSlopeJoin
import QuantumCommon.BinErrorFine
import QuantumCommon.BinLine

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QuantumCommon

set_option maxHeartbeats 2200000

variable {I U V : Type} [Fintype U] [Fintype V]

def binDepth (K : ℕ) := max 5 (8*K*(K-1)*(K-2)-1)

/-- All directions use the same table. Only the scalar at which the interval
hypothesis is read varies with the positive threshold. -/
theorem binTable_cond {A : U → Matrix I I ℂ} {B : V → Matrix I I ℂ}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hs : ∑ i, A i = ∑ i, B i) (hp : (∑ i, B i).PosDef)
    {a : U → ℕ} {b : V → ℕ} {K N : ℕ}
    (ha : ∀ i, a i ≤ K) (hb : ∀ i, b i ≤ K) (hi : BinInterval A B a b)
    (t : ℝ)
    (hslope : BinBounds (binDepth K) (binH (fun k => binF N (2^k * t)))) :
    (binEval A (fun i => binF N (2^a i * t)) -
     binEval B (fun i => binF N (2^b i * t))).PosDef := by
  obtain ⟨z,hz,hu,c,he⟩ := binError_fine K (fun k => binF N (2^k * t)) hslope
  exact binLine_transfer hA hB hs hp ha hb hi hz hu (hslope.pos 0) (fun k => binF N (2^k * t)) he

theorem binTable {A : U → Matrix I I ℂ} {B : V → Matrix I I ℂ}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hs : ∑ i, A i = ∑ i, B i) (hp : (∑ i, B i).PosDef)
    {a : U → ℕ} {b : V → ℕ} {K N : ℕ}
    (ha : ∀ i, a i ≤ K) (hb : ∀ i, b i ≤ K) (hi : BinInterval A B a b)
    (hN : 6*K*(K-1)*(K-2) ≤ N+5) (t : ℝ) (ht : 0 < t) :
    (binEval A (fun i => binF N (2^a i * t)) -
     binEval B (fun i => binF N (2^b i * t))).PosDef :=
  binTable_cond hA hB hs hp ha hb hi t
    (binSlope_effective N _ (le_max_left _ _) (binError_index K N hN) t ht)

theorem binF_mono (N : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : binF N x ≤ binF N y := by
  unfold binF binMean
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by unfold binWeight; positivity)
  have h₀ : 0 ≤ y := hx.trans hy
  unfold binG
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (2:ℝ)^(0+i))]

/-- Rounded inverse spectra may use any common scale. -/
theorem binTable_round {A : U → Matrix I I ℂ} {B : V → Matrix I I ℂ}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hs : ∑ i, A i = ∑ i, B i) (hp : (∑ i, B i).PosDef)
    {a : U → ℕ} {b : V → ℕ} {K N : ℕ}
    (ha : ∀ i, a i ≤ K) (hb : ∀ i, b i ≤ K) (hi : BinInterval A B a b)
    {x : U → ℝ} {y : V → ℝ} {r : ℝ} (hr : 0 < r)
    (hx : ∀ i, 2^a i * r ≤ x i) (hy : ∀ i, y i ≤ 2^b i * r) (hy0 : ∀ i, 0 ≤ y i)
    (t : ℝ) (ht : 0 < t)
    (hd : BinBounds (binDepth K) (binH (fun k => binF N (2^k * (r*t))))) :
    (binEval A (fun i => binF N (x i * t)) -
     binEval B (fun i => binF N (y i * t))).PosDef := by
  have e := binTable_cond hA hB hs hp ha hb hi _ hd
  have l : ∀ i, binF N (2^a i * (r*t)) ≤ binF N (x i * t) := by
    intro i
    rw [← mul_assoc]
    exact binF_mono N (by positivity) (mul_le_mul_of_nonneg_right (hx i) ht.le)
  have m : ∀ i, binF N (y i * t) ≤ binF N (2^b i * (r*t)) := by
    intro i
    rw [← mul_assoc]
    exact binF_mono N (mul_nonneg (hy0 i) ht.le) (mul_le_mul_of_nonneg_right (hy i) ht.le)
  convert e.add_posSemidef ((binEval_mono hA l).add (binEval_mono hB m)) using 1
  abel

end QuantumCommon
