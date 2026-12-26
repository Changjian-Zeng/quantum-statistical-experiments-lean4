import QuantumCommon.BinCompression
import QuantumCommon.BinResolvent
import QuantumCommon.BinTable

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QuantumCommon

open QCert
open scoped Kronecker
set_option maxHeartbeats 1200000

variable {I U : Type} [Fintype U] [DecidableEq U]

def binProduct (N : ℕ) (A : Sq U) : Sq (U × Fin (N+1)) :=
  A ⊗ₖ realDiag (binAux N)

def binTest (N : ℕ) (A : Sq U) (J : Matrix U I ℂ) (t : ℝ) : Sq I :=
  (binLift N J)ᴴ * (binProduct N A + t • 1)⁻¹ * binLift N J

theorem binTensor_diag (N : ℕ) (J : Matrix U I ℂ) {x : U → ℝ} {t : ℝ}
    (hx : ∀ i, 0 < x i) (ht : 0 < t) :
    t • binTest N (realDiag x) J t =
      binEval (binEffects J) (fun i => binF N ((x i)⁻¹ * (binNorm N * t))) := by
  rw [binTest, binProduct, binAux_inverse N hx ht, binEffects_eval]
  ext i j
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.smul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [realDiag, mul_diagonal, conjTranspose_apply, binLift, of_apply,
    star_mul, Complex.real_smul, binF_resolvent N (hx u) ht, Complex.ofReal_mul,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [← binAnchor_weight N k]
  ring

theorem binTensor_test {V : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {J : Matrix U I ℂ} {L : Matrix V I ℂ}
    (hJ : Jᴴ * J = 1) (hL : Lᴴ * L = 1)
    {x : U → ℝ} {y : V → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    {a : U → ℕ} {b : V → ℕ} {K N : ℕ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ i, a i ≤ K) (hb : ∀ i, b i ≤ K)
    (hx₀ : ∀ i, 2^a i * r ≤ (x i)⁻¹) (hy₀ : ∀ i, (y i)⁻¹ ≤ 2^b i * r)
    (hi : BinInterval (binEffects J) (binEffects L) a b)
    (hd : ∀ s : ℝ, 0 < s → BinBounds (binDepth K) (binH (fun k => binF N (2^k * s))))
    (t : ℝ) (ht : 0 < t) :
    (binTest N (realDiag x) J t - binTest N (realDiag y) L t).PosDef := by
  have hs : ∑ i, binEffects J i = ∑ i, binEffects L i := by
    rw [binEffects_sum, binEffects_sum, hJ, hL]
  have hp : (∑ i, binEffects L i).PosDef := by
    rw [binEffects_sum, hL]
    exact PosDef.one
  have ht' := mul_pos (binNorm_pos N) ht
  have e := binTable_round (binEffects_psd J) (binEffects_psd L) hs hp ha hb hi
    (x := fun i => (x i)⁻¹) (y := fun i => (y i)⁻¹) hr hx₀ hy₀
    (fun i => (inv_pos.mpr (hy i)).le) _ ht' (hd _ (mul_pos hr ht'))
  rw [← binTensor_diag N J hx ht, ← binTensor_diag N L hy ht, ← smul_sub] at e
  simpa only [inv_smul_smul₀ ht.ne'] using e.smul (inv_pos.mpr ht)

end QuantumCommon
