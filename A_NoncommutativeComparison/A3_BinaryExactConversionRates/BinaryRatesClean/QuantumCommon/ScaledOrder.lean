import QuantumCommon.ScaleBlock
import QuantumCommon.PSDRoot
import QuantumCommon.SupportGap

namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B : Sq I} {C D : Sq J} {n m : ℕ}

theorem scaled_root_order (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hc : IsQuantumState C) (hd : IsQuantumState D)
    (hn : 0 < n) (hm : 0 < m)
    (h : sharedBlocks (binaryRows A B) (binaryRows C D) n m)
    {t u : ℝ} (he : n*t = m*u) :
    commonRoot A (tiltRow B t) ^ n ≤ commonRoot C (tiltRow D u) ^ m := by
  obtain ⟨κ,f,d,K,L,hk,hl,hs,hf⟩ := h
  obtain ⟨c,hp,hc'⟩ := (positive_common_iff hk.1 hl.1).mpr hs
  have hx : ∀ i, (binaryRows A B i).trace = 1 := by
    intro i
    fin_cases i
    · exact ha.2
    · exact hb.2
  have hy : ∀ i, (binaryRows C D i).trace = 1 := by
    intro i
    fin_cases i
    · exact hc.2
    · exact hd.2
  have stab := fixed_stable (binaryRows A B) (binaryRows C D) (binaryRows K L) hx hy
  have hbt := tiltRow_psd hb.1 t
  have hdu := tiltRow_psd hd.1 u
  apply root_order_factor (psd_mass_nn ha.1 hbt) (psd_mass_nn hc.1 hdu)
    (psd_root_limit ha.1 hbt) (psd_root_limit hc.1 hdu) hn hm hp
  intro k
  have he' : (↑(n*k:ℕ):ℝ)*t = (↑(m*k:ℕ):ℝ)*u := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_right_comm,he,mul_right_comm]
  exact scaled_factor ha.1 hbt hk hl hp hc' (scaled_block he' (repeat_block stab hf k))

theorem singular_root_order (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hc : IsQuantumState C) (hd : IsQuantumState D)
    (hn : 0 < n) (hm : 0 < m)
    (h : sharedBlocks (binaryRows A B) (binaryRows C D) n m) :
    commonRoot A B ^ n ≤ commonRoot C D ^ m := by
  simpa [tiltRow] using scaled_root_order ha hb hc hd hn hm h (t := 0) (u := 0) (by simp)

end QuantumCommon
