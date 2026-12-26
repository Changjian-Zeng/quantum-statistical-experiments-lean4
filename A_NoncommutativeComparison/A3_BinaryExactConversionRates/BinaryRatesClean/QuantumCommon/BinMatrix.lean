import QuantumCommon.BinBase

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QuantumCommon

set_option maxHeartbeats 800000

variable {I U V : Type} [Fintype U] [Fintype V]

def binEval (A : U → Matrix I I ℂ) (f : U → ℝ) : Matrix I I ℂ :=
  ∑ i, f i • A i

theorem binEval_mono {A : U → Matrix I I ℂ} (hA : ∀ i, (A i).PosSemidef)
    {f g : U → ℝ} (hf : ∀ i, f i ≤ g i) :
    (binEval A g - binEval A f).PosSemidef := by
  unfold binEval
  rw [← sum_sub_distrib]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  rw [← sub_smul]
  exact (hA i).smul (sub_nonneg.mpr (hf i))

theorem binEval_affine (A : U → Matrix I I ℂ) (f : U → ℝ) (u v : ℝ) :
    binEval A (fun i => u + v * f i) = u • (∑ i, A i) + v • binEval A f := by
  simp only [binEval, add_smul, mul_smul, sum_add_distrib, smul_sum]

/-- A common positive definite total suffices. No rank or commutation condition
is imposed on individual effects, and the two index sets can be unrelated. -/
theorem binEval_transfer {A : U → Matrix I I ℂ} {B : V → Matrix I I ℂ}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hs : ∑ i, A i = ∑ i, B i) (hp : (∑ i, B i).PosDef)
    {a f : U → ℝ} {b g : V → ℝ} (hd : (binEval A a - binEval B b).PosSemidef)
    {u v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 < δ)
    (ha : ∀ i, u + v * a i ≤ f i) (hb : ∀ i, g i ≤ (u-δ) + v * b i) :
    (binEval A f - binEval B g).PosDef := by
  have e := binEval_mono hA ha
  have l := binEval_mono hB hb
  rw [binEval_affine, hs] at e
  rw [binEval_affine, sub_smul] at l
  have r := ((hp.smul hδ).add_posSemidef (hd.smul hv)).add_posSemidef (e.add l)
  rw [smul_sub] at r
  convert r using 1
  abel

def BinInterval (A : U → Matrix I I ℂ) (B : V → Matrix I I ℂ)
    (a : U → ℕ) (b : V → ℕ) : Prop :=
  ∀ z : ℝ, 1/2 ≤ z → z ≤ 2 →
    (binEval A (fun i => binSum z (a i)) -
     binEval B (fun i => binSum z (b i + 1))).PosSemidef

end QuantumCommon
