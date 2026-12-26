import QuantumCommon.OrderShortTransferCore
import QuantumCommon.OrderNonorth

/-! A nonzero product of auxiliary rows suffices. One equality at an
endpoint is enough, and the other scale need not be optimal. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B : Sq I} {C D W : Sq J} {n m : ℕ} {x y : ℝ}

theorem short_transfer_overlap_block (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hc : IsQuantumState C) (hd : IsQuantumState D) (hn : 0 < n)
    (hs : overlapBlocks (binaryRows C D) (binaryRows A B) n m)
    (he : x^n = commonProfile A B 0 ^ m ∨ y^n = commonProfile A B 1 ^ m)
    (hw : IsQuantumState W)
    (hxw : (C - (x:ℂ) • W).PosSemidef) (hyw : (D - (y:ℂ) • W).PosSemidef)
    (hx : 0 < x) (hy : 0 < y) :
    ∃ U : Sq (IxPow I m), IsQuantumState U ∧
      (tpow A m - ((x^n:ℝ):ℂ) • U).PosSemidef ∧
      (tpow B m - ((y^n:ℝ):ℂ) • U).PosSemidef := by
  obtain ⟨κ,f,d,K,L,hk,hl,hi,h⟩ := hs
  have hv : IsQuantumState (tpow W n) :=
    ⟨tpow_psd hw.1 n,by rw [tpow_trace,hw.2,one_pow]⟩
  obtain ⟨T,hA,hB⟩ := source_common_general hv
    ((short_power_iff hx hw.1 hc.1 hn).mpr hxw)
    ((short_power_iff hy hw.1 hd.1 hn).mpr hyw) hk hl h
  have he' : x^n = commonProfile (tpow A m) (tpow B m) 0 ∨
      y^n = commonProfile (tpow A m) (tpow B m) 1 := by
    rwa [profile_tpow ha.1 hb.1 m (Set.left_mem_Icc.mpr zero_le_one),
      profile_tpow ha.1 hb.1 m (Set.right_mem_Icc.mpr zero_le_one)]
  exact nonorth_order_cancel (tpow_psd ha.1 m) (tpow_psd hb.1 m) hk.1 hl.1 hi
    (pow_pos hx n) (pow_pos hy n) he' T hA hB

theorem short_transfer_overlap (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hc : IsQuantumState C) (hd : IsQuantumState D) (hn : 0 < n) (hm : 0 < m)
    (hs : overlapBlocks (binaryRows C D) (binaryRows A B) n m)
    (he : commonProfile C D 0 ^ n = commonProfile A B 0 ^ m) (hw : IsQuantumState W)
    (hxw : (C - (x:ℂ) • W).PosSemidef) (hyw : (D - (y:ℂ) • W).PosSemidef)
    (ex : x = commonProfile C D 0) (hx : 0 < x) (hy : 0 < y) :
    ∃! V : Sq I, IsQuantumState V ∧
      (A - (commonProfile A B 0:ℂ) • V).PosSemidef ∧
      (B - (exp (n*log y/m):ℂ) • V).PosSemidef := by
  have e : x^n = commonProfile A B 0 ^ m := by rw [ex,he]
  exact short_transfer_core ha.1 hb.1 hm hx hy e
    (short_transfer_overlap_block ha hb hc hd hn hs (.inl e) hw hxw hyw hx hy)

theorem short_transfer_overlap_right (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hc : IsQuantumState C) (hd : IsQuantumState D) (hn : 0 < n) (hm : 0 < m)
    (hs : overlapBlocks (binaryRows C D) (binaryRows A B) n m)
    (he : commonProfile C D 1 ^ n = commonProfile A B 1 ^ m) (hw : IsQuantumState W)
    (hxw : (C - (x:ℂ) • W).PosSemidef) (hyw : (D - (y:ℂ) • W).PosSemidef)
    (ey : y = commonProfile C D 1) (hx : 0 < x) (hy : 0 < y) :
    ∃! V : Sq I, IsQuantumState V ∧
      (B - (commonProfile A B 1:ℂ) • V).PosSemidef ∧
      (A - (exp (n*log x/m):ℂ) • V).PosSemidef := by
  have e : y^n = commonProfile A B 1 ^ m := by rw [ey,he]
  obtain ⟨U,hu,hA,hB⟩ := short_transfer_overlap_block ha hb hc hd hn hs (.inr e)
    hw hxw hyw hx hy
  rw [profile_one_swap ha.1 hb.1] at e ⊢
  exact short_transfer_core hb.1 ha.1 hm hy hx e ⟨U,hu,hB,hA⟩

end QuantumCommon
