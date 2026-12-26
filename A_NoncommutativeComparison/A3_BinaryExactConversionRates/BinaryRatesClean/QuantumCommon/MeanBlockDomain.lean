import QuantumCommon.OrderDomain
import QuantumCommon.Positive
import QuantumCommon.WordPower

/-! Support inclusion travels through exact conversion and can be read
off one surviving output. This also permits zero input copies. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1500000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {R A : Sq I} {n m : ℕ}

omit [DecidableEq I] in
theorem mean_domain_tpow (ha : A.PosSemidef) (hr : R.PosSemidef)
    (h : supportedIn A R) (n : ℕ) : supportedIn (tpow A n) (tpow R n) := by
  induction n with
  | zero =>
    apply domain_of_le
    change ((1 : Sq Unit) - 1).PosSemidef
    rw [sub_self]
    exact PosSemidef.zero
  | succ n ih => exact domain_tensor (I:=I) (J:=IxPow I n) (K:=tpow A n) ha (tpow_psd hr n) h ih

omit [DecidableEq I] in
theorem mean_domain_power (ha : A.PosSemidef) (hr : R.PosSemidef)
    (h : supportedIn A R) (n : ℕ) : supportedIn (tensorPowerMat A n) (tensorPowerMat R n) := by
  rw [← tpow_word,← tpow_word]
  exact domain_map (positiveReindex (recursiveWord I n)) (mean_domain_tpow ha hr h n)

theorem mean_domain_exact (i : τ) (h : Exact X Y)
    (hs : ∀ j, supportedIn (X j) (X i)) : ∀ j, supportedIn (Y j) (Y i) := by
  obtain ⟨T,hT⟩ := exact_positive h
  intro j
  rw [← hT j,← hT i]
  exact domain_map T (hs j)

theorem mean_domain_discard (i : τ) (hy : ∀ j, IsQuantumState (Y j))
    (hm : 0 < m) (hs : ∀ j, supportedIn (tensorPowerMat (Y j) m) (tensorPowerMat (Y i) m)) :
    ∀ j, supportedIn (Y j) (Y i) :=
  mean_domain_exact i ((plain_one_iff Y Y m).mp
    (discard_power Y (fun j => (hy j).2) hm)) hs

theorem mean_domain_plain (i : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hs : ∀ j, supportedIn (X j) (X i)) (hm : 0 < m) (h : plainBlocks X Y n m) :
    ∀ j, supportedIn (Y j) (Y i) :=
  mean_domain_discard i hy hm (mean_domain_exact i h
    (fun j => mean_domain_power (hx j).1 (hx i).1 (hs j) n))

end QuantumCommon