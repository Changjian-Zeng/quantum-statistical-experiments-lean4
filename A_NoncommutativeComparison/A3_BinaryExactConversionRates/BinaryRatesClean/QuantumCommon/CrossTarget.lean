import QuantumCommon.CrossStrict
import QuantumCommon.MaskPrepare
import QuantumCommon.SingularPairWeighBlock

/-! Exact comparison with any quantum target from a ternary source. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter Real
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
  {n m : ℕ} {x y t : ℝ}

theorem cross_to_target (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (n m : ℕ) :
    plainBlocks (crossPair x y) (binaryRows A B) n m ↔
    ∃ W : Sq (Fin m → I), IsQuantumState W ∧
      (tensorPowerMat A m - ((x^n:ℝ):ℂ) • W).PosSemidef ∧
      (tensorPowerMat B m - ((y^n:ℝ):ℂ) • W).PosSemidef := by
  have hn {r : ℝ} (h : r ∈ Set.Icc (0:ℝ) 1) : r^n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨pow_nonneg h.1 n,pow_le_one₀ h.1 h.2⟩
  rw [← ternary_exact_iff (hn hx) (hn hy) (tensorPowerMat_isQuantumState ha m)
    (tensorPowerMat_isQuantumState hb m)]
  have he : (fun i => tensorPowerMat (binaryRows A B i) m) =
      binaryRows (tensorPowerMat A m) (tensorPowerMat B m) := by
    funext i
    fin_cases i <;> rfl
  rw [plainBlocks,he]
  exact ⟨exact_trans (cross_codec hx hy n).2,exact_trans (cross_codec hx hy n).1⟩

theorem cross_to_mass (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (he : (n:ℝ)*log (x/y) = m*t) :
    plainBlocks (crossPair x y) (binaryRows A B) n m ↔
    x^n ≤ maximalMass A (tiltRow B t) m :=
  (cross_to_target ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ ha hb n m).trans
    (weighted_block_iff ha hb hx.1 hy.1 he)

theorem cross_to_eventually (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (hg : ∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ^ n < commonProfile A B s ^ m) :
    ∀ᶠ k : ℕ in atTop, plainBlocks (crossPair x y) (binaryRows A B) (k*n) (k*m) := by
  let t := (n:ℝ)*log (x/y)/m
  have he : (n:ℝ)*log (x/y) = m*t :=
    (mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0)).symm
  have hg' := strict_edge_scaled hx.1 hy.1 ha hb he hg
  filter_upwards [strict_mass_eventually hx.1 ha.1 (tiltRow_psd hb.1 t) hm hg'] with k hk
  have he' : ((k*n:ℕ):ℝ)*log (x/y) = ((k*m:ℕ):ℝ)*t := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,he,mul_assoc]
  exact (cross_to_mass hx hy ha hb he').mpr hk.le

end QuantumCommon
