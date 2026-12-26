import QuantumCommon.SingularPairPower
import QuantumCommon.ProfileOrder

/-! Reindex an arbitrary, possibly empty block as a single experiment.
This avoids dividing by a zero length when comparing tilted profiles. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1200000
variable {I J κ : Type}

private def oneLetter (I : Type) : (Fin 1 → I) ≃ I where
  toFun x := x 0
  invFun i := fun _ => i
  left_inv x := funext fun j => congrArg x (Subsingleton.elim 0 j)
  right_inv _ := rfl

private theorem single_row_kept (X Y : Sq I) (P Q : Sq κ) (i : Fin 2) :
    let e := (oneLetter I).prodCongr (Equiv.refl κ)
    (binaryRows (X ⊗ₖ P) (Y ⊗ₖ Q) i).submatrix e e =
      tensorPowerMat (binaryRows X Y i) 1 ⊗ₖ binaryRows P Q i := by
  dsimp only
  ext x y
  fin_cases i <;> simp [binaryRows,oneLetter,tensorPowerMat_apply]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A B : Sq I} {C D : Sq J} {n m : ℕ}

theorem block_as_single (h : sharedBlocks (binaryRows A B) (binaryRows C D) n m) :
    sharedBlocks (binaryRows (tpow A n) (tpow B n))
      (binaryRows (tpow C m) (tpow D m)) 1 1 := by
  obtain ⟨κ,f,d,K,L,hk,hl,hs,hf⟩ := h
  refine ⟨κ,f,d,K,L,hk,hl,hs,?_⟩
  have hh := (common_relabel_iff ((oneLetter (IxPow I n)).prodCongr (Equiv.refl κ))
    ((oneLetter (IxPow J m)).prodCongr (Equiv.refl κ))
    (binaryRows (tpow A n ⊗ₖ K) (tpow B n ⊗ₖ L))
    (binaryRows (tpow C m ⊗ₖ K) (tpow D m ⊗ₖ L))).mp (kept_word_iff.mpr hf)
  simpa only [fixedBlocks, Exact, single_row_kept] using hh

omit [DecidableEq I] in
private theorem state_word (ha : IsQuantumState A) (n : ℕ) : IsQuantumState (tpow A n) :=
  ⟨tpow_psd ha.1 n, by rw [tpow_trace,ha.2,one_pow]⟩

theorem shared_profile_order_all (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hc : IsQuantumState C) (hd : IsQuantumState D)
    (h : sharedBlocks (binaryRows A B) (binaryRows C D) n m) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile A B s ^ n ≤ commonProfile C D s ^ m := by
  intro s hs
  have hu := shared_profile_order (state_word ha n) (state_word hb n)
    (state_word hc m) (state_word hd m) zero_lt_one zero_lt_one (block_as_single h) s hs
  rwa [pow_one,pow_one,profile_tpow ha.1 hb.1 n hs,profile_tpow hc.1 hd.1 m hs] at hu

end QuantumCommon
