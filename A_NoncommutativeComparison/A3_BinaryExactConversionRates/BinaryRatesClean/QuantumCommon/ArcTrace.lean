import QuantumCommon.ArcTransfer
import QuantumCommon.ArcTaylorOrbitFamily

/-! Tensor powers remove the finite-dimensional losses. This comparison
does not assume an irreducible decomposition or continuity of the test. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : Sq I} {N : Sq J} {p D : ℝ} {S : StarSubalgebra ℂ (Sq I)}
    {R : StarSubalgebra ℂ (Sq J)} {X : τ → Sq I} {Y : τ → Sq J}

theorem arcTransfer_finite [Nonempty I] (T : CPTPMap I J) (ht : ∀ i, T.apply (X i) = Y i)
    (hx : ∀ i, (X i).PosSemidef) (hs : ∀ i, X i ∈ S) (hr : ∀ i, Y i ∈ R)
    (hm : M.PosSemidef) (hm' : M ∈ S) (hn : N.PosSemidef)
    (hp : 1 ≤ p) (hd : 1 ≤ D) (hc : (finrank ℂ S:ℝ) ≤ D) (hc' : (finrank ℂ R:ℝ) ≤ D)
    (hg : ArcOrder p X Y M N) (hsym : ∀ P, T.apply P ∈ R) :
    arcSlackNorm M p ≤ D^4 * arcSlackNorm N p := by
  apply arcTransfer T ht hx hs hr hm hm' hn hp hd hc hc' hg
  exact fun P hP => arcOrbitFamily (T.apply_posSemidef hP) (hsym P)

theorem arcTrace_norm [Nonempty I] (h : Exact X Y) (hx : ∀ i, (X i).PosSemidef)
    (hm : M.PosDef) (hn : N.PosDef) (hp : 1 ≤ p)
    (hg : ∀ n : ℕ, 0 < n → ArcOrder p (fun i => tensorPowerMat (X i) n)
      (fun i => tensorPowerMat (Y i) n) (tensorPowerMat M n) (tensorPowerMat N n)) :
    arcSlackNorm M p ≤ arcSlackNorm N p := by
  let k := Fintype.card I ^ 2 + Fintype.card J ^ 2
  obtain ⟨T,ht⟩ := h
  apply arcSlackHolder_limit (k:=k) (arcSlackNorm_nonneg hn.posSemidef p)
  intro n hpos
  obtain ⟨U,hs,hu⟩ := arcSlack_parallel T n
  have hm' : 1 ≤ (n:ℝ)+1 := by simp
  have b (A : Type) [Fintype A] [DecidableEq A] (ha : Fintype.card A^2 ≤ k) :
      (finrank ℂ (arcOrbit A n):ℝ) ≤ ((n:ℝ)+1)^k := by
    refine le_trans ?_ (pow_le_pow_right₀ hm' ha)
    exact_mod_cast arcOrbit_finrank A n
  rw [← arcSlackNorm_tensor hm,← arcSlackNorm_tensor hn]
  exact arcTransfer_finite (S := arcOrbit I n) (R := arcOrbit J n) U
    (fun i => by rw [hu,ht]) (fun i => tensorPowerMat_posSemidef (hx i) n)
    (fun i => arcOrbit_tensor (X i) n) (fun i => arcOrbit_tensor (Y i) n)
    (tensorPowerMat_posSemidef hm.posSemidef n) (arcOrbit_tensor M n)
    (tensorPowerMat_posSemidef hn.posSemidef n) hp (one_le_pow₀ hm')
    (b I (Nat.le_add_right _ _)) (b J (Nat.le_add_left _ _)) (hg n hpos) hs

theorem arcTrace_mono [Nonempty I] (h : Exact X Y) (hx : ∀ i, (X i).PosSemidef)
    (hm : M.PosDef) (hn : N.PosDef) (hp : 1 ≤ p)
    (hg : ∀ n : ℕ, 0 < n → ArcOrder p (fun i => tensorPowerMat (X i) n)
      (fun i => tensorPowerMat (Y i) n) (tensorPowerMat M n) (tensorPowerMat N n)) :
    (mpow M p).trace.re ≤ (mpow N p).trace.re := by
  have hh := arcTrace_norm h hx hm hn hp hg
  have hpp := zero_lt_one.trans_le hp
  have e := Real.rpow_le_rpow (arcSlackNorm_nonneg hm.posSemidef p) hh hpp.le
  unfold arcSlackNorm at e
  have s := (Complex.nonneg_iff.mp (arcSlack_mpow_psd hm.posSemidef p).trace_nonneg).1
  have t := (Complex.nonneg_iff.mp (arcSlack_mpow_psd hn.posSemidef p).trace_nonneg).1
  rwa [one_div,Real.rpow_inv_rpow s hpp.ne',Real.rpow_inv_rpow t hpp.ne'] at e

end QuantumCommon
