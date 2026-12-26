import QuantumCommon.OrderReduce
import QuantumCommon.OrderSourceGeneral
import QuantumCommon.OrderScaleLoss
import QuantumCommon.SingularPairWeigh

/-! The loss depends only on the retained, nonorthogonal auxiliary
pair. It is uniform over the input and output pairs and block sizes. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

theorem overlap_factor {κ : Type} [Fintype κ] [DecidableEq κ] {K L : Sq κ}
    (hk : IsQuantumState K) (hl : IsQuantumState L) (hne : K*L ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      {A B : Sq I} {C D : Sq J} {n m : ℕ},
      A.PosSemidef → B.PosSemidef → C.PosSemidef → D.PosSemidef →
      fixedBlocks (binaryRows A B) (binaryRows C D) (binaryRows K L) n m →
      maximalMass A B n * c ≤ maximalMass C D m := by
  obtain ⟨V,hv,hvn,hvk,hpush⟩ := uniform_right hk.1 hl.1 hne
  obtain ⟨c,hc,hc'⟩ := scale_loss hk hv hvn hvk
  refine ⟨c,hc,?_⟩
  intro I J fI dI fJ dJ A B C D n m ha hb hd he h
  rcases (psd_mass_nn ha hb n).eq_or_lt with h₀|hp
  · rw [← h₀,zero_mul]
    exact psd_mass_nn hd he m
  let M := maximalMass A B n
  have hw : ∃ W : Sq (IxPow I n), IsQuantumState W ∧
      (tpow A n - (M:ℂ) • W).PosSemidef ∧ (tpow B n - (M:ℂ) • W).PosSemidef := by
    apply (weighted_mass_psd_iff (tpow_psd ha n) (tpow_psd hb n) hp hp).mpr
    rw [div_self hp.ne',Complex.ofReal_one,one_smul]
    exact le_rfl
  obtain ⟨W,hW,hA,hB⟩ := hw
  obtain ⟨T,hC,hD⟩ := source_common_general hW hA hB hk hl h
  have hV := hpush T (tpow_psd hd m) (tpow_psd he m) hp hp hC hD
  have hu := hc' _ _ _ M M 0 hp hp (by rw [exp_zero,div_self hp.ne']) T hC hV
  rw [tiltRow,exp_zero,Complex.ofReal_one,one_smul,mul_comm c M] at hu
  exact hu

end QuantumCommon
