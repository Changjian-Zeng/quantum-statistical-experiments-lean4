import QuantumCommon.OrderSource
import QuantumCommon.OrderCancel
import QuantumCommon.InteriorTight

/-! Every tight profile comparison cancels a returned auxiliary
experiment with nonzero support intersection, including orders zero and one. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

theorem endpoint_block_cancel (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B)
    (he : x^n = commonProfile A B 0 ^ m ∨ y^n = commonProfile A B 1 ^ m) :
    sharedBlocks (crossPair x y) (binaryRows A B) n m ↔
      plainBlocks (crossPair x y) (binaryRows A B) n m := by
  refine ⟨?_,ordinary_shared⟩
  rintro ⟨κ,f,d,K,L,hk,hl,hi,h⟩
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  obtain ⟨T,hA,hB⟩ := source_common_map hx' hy' hk hl h
  have h' : x^n = commonProfile (tpow A m) (tpow B m) 0 ∨
      y^n = commonProfile (tpow A m) (tpow B m) 1 := by
    rwa [profile_tpow ha.1 hb.1 m (Set.left_mem_Icc.mpr zero_le_one),
      profile_tpow ha.1 hb.1 m (Set.right_mem_Icc.mpr zero_le_one)]
  exact (ordinary_iff_order hx' hy' ha hb n m).mpr
    (order_cancel_at_either (tpow_psd ha.1 m) (tpow_psd hb.1 m)
      hk.1 hl.1 hi (pow_pos hx.1 n) (pow_pos hy.1 n) h' T hA hB)

theorem closed_order_cancel (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : edgeSeg x y s ^ n = commonProfile A B s ^ m) :
    sharedBlocks (crossPair x y) (binaryRows A B) n m ↔
      plainBlocks (crossPair x y) (binaryRows A B) n m := by
  rcases hs.1.eq_or_lt with e|l
  · subst s
    rw [edgeSeg,ite_eq_left ⟨hx.1,hy.1⟩,zero_mul,exp_zero,mul_one] at ht
    exact endpoint_block_cancel hx hy ha hb (Or.inl ht)
  rcases hs.2.eq_or_lt with e|u
  · subst s
    rw [edgeSeg,ite_eq_left ⟨hx.1,hy.1⟩,one_mul,exp_log (div_pos hy.1 hx.1),
      mul_div_cancel₀ _ hx.1.ne'] at ht
    exact endpoint_block_cancel hx hy ha hb (Or.inr ht)
  exact tight_quantum_cancel hx hy ha hb hm ⟨l,u⟩ ht

end QuantumCommon
