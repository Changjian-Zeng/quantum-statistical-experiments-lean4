import QuantumCommon.OrderScaleFactor
import QuantumCommon.OrderNonorth
import QuantumCommon.SingularPairBlock

/-! The full profile comparison with a nonorthogonal auxiliary pair.
Each block may choose a new dimension and a new pair. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1200000
variable {I J κ : Type}

private def letterOverlap (I : Type) : (Fin 1 → I) ≃ I where
  toFun x := x 0
  invFun i := fun _ => i
  left_inv x := funext fun j => congrArg x (Subsingleton.elim 0 j)
  right_inv _ := rfl

private theorem single_row_overlap (X Y : Sq I) (P Q : Sq κ) (i : Fin 2) :
    let e := (letterOverlap I).prodCongr (Equiv.refl κ)
    (binaryRows (X ⊗ₖ P) (Y ⊗ₖ Q) i).submatrix e e =
      tensorPowerMat (binaryRows X Y i) 1 ⊗ₖ binaryRows P Q i := by
  dsimp only
  ext x y
  fin_cases i <;> simp [binaryRows,letterOverlap,tensorPowerMat_apply]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A B : Sq I} {C D : Sq J} {n m : ℕ}

theorem overlap_root_order (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hc : IsQuantumState C) (hd : IsQuantumState D)
    (hn : 0 < n) (hm : 0 < m)
    (h : overlapBlocks (binaryRows A B) (binaryRows C D) n m)
    {t u : ℝ} (he : n*t = m*u) :
    commonRoot A (tiltRow B t) ^ n ≤ commonRoot C (tiltRow D u) ^ m := by
  obtain ⟨κ,f,d,K,L,hk,hl,hs,hf⟩ := h
  obtain ⟨c,hp,hc'⟩ := overlap_factor hk hl hs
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
  exact hc' ha.1 hbt hc.1 hdu (scaled_block he' (repeat_block stab hf k))

theorem overlap_profile_order (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hc : IsQuantumState C) (hd : IsQuantumState D) (hn : 0 < n) (hm : 0 < m)
    (h : overlapBlocks (binaryRows A B) (binaryRows C D) n m) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile A B s ^ n ≤ commonProfile C D s ^ m :=
  (scale_iff_profile ha.1 hb.1 hc.1 hd.1 hm).mp
    (fun _ _ he => overlap_root_order ha hb hc hd hn hm h he)

theorem overlap_as_single (h : overlapBlocks (binaryRows A B) (binaryRows C D) n m) :
    overlapBlocks (binaryRows (tpow A n) (tpow B n))
      (binaryRows (tpow C m) (tpow D m)) 1 1 := by
  obtain ⟨κ,f,d,K,L,hk,hl,hs,hf⟩ := h
  refine ⟨κ,f,d,K,L,hk,hl,hs,?_⟩
  have hh := (common_relabel_iff ((letterOverlap (IxPow I n)).prodCongr (Equiv.refl κ))
    ((letterOverlap (IxPow J m)).prodCongr (Equiv.refl κ))
    (binaryRows (tpow A n ⊗ₖ K) (tpow B n ⊗ₖ L))
    (binaryRows (tpow C m ⊗ₖ K) (tpow D m ⊗ₖ L))).mp (kept_word_iff.mpr hf)
  simpa only [fixedBlocks, Exact, single_row_overlap] using hh

omit [DecidableEq I] in
private theorem overlap_word (ha : IsQuantumState A) (n : ℕ) : IsQuantumState (tpow A n) :=
  ⟨tpow_psd ha.1 n, by rw [tpow_trace,ha.2,one_pow]⟩

theorem overlap_profile_order_all (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hc : IsQuantumState C) (hd : IsQuantumState D)
    (h : overlapBlocks (binaryRows A B) (binaryRows C D) n m) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile A B s ^ n ≤ commonProfile C D s ^ m := by
  intro s hs
  have hu := overlap_profile_order (overlap_word ha n) (overlap_word hb n)
    (overlap_word hc m) (overlap_word hd m) zero_lt_one zero_lt_one (overlap_as_single h) s hs
  rwa [pow_one,pow_one,profile_tpow ha.1 hb.1 n hs,profile_tpow hc.1 hd.1 m hs] at hu

end QuantumCommon
