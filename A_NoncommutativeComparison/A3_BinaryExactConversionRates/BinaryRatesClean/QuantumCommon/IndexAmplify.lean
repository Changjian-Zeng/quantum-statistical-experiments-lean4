import QuantumCommon.IndexOrderBitFlip
import QuantumCommon.IndexDegreeGap
import QuantumCommon.IndexCovered

/-! Suppressing one letter per output by an arbitrarily large factor. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

theorem indexGap_parameter {d a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (K : ℕ) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1,
      1/(2*d) ≤ (1+t)/d ∧
      d * ((1+t)/d) * (((1-t)/d) / ((1+t)/d))^(1/a) ≤ (1/(2*d))^K := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  let b := (1/(2*d))^K / 2
  have hb : 0 < b := by unfold b; positivity
  have hlt : b < 1 := by
    have e := pow_le_one₀ (by positivity : 0 ≤ 1/(2*d))
      (by rw [div_le_one (by positivity)]; linarith) (n := K)
    unfold b
    linarith
  let t := 1 - b^a
  have ht : 0 < t := sub_pos.mpr (Real.rpow_lt_one hb.le hlt ha)
  have ht' : t < 1 := sub_lt_self _ (Real.rpow_pos_of_pos hb _)
  have hu : (((1-t)/d) / ((1+t)/d)) ≤ b^a := by
    rw [div_div_div_cancel_right₀ hd'.ne',div_le_iff₀ (by positivity)]
    have e : 1-t = b^a := by unfold t; ring
    rw [e]
    nlinarith [mul_pos (Real.rpow_pos_of_pos hb a) ht]
  have hv := Real.rpow_le_rpow (by have := sub_pos.mpr ht'; positivity) hu
    (one_div_pos.mpr ha).le
  rw [← Real.rpow_mul hb.le, mul_one_div_cancel ha.ne', Real.rpow_one] at hv
  refine ⟨t,⟨ht,ht'⟩,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) hd']
    nlinarith
  · rw [mul_div_cancel₀ _ hd'.ne']
    calc
      _ ≤ (1+t)*b := mul_le_mul_of_nonneg_left hv (by positivity)
      _ ≤ 2*b := mul_le_mul_of_nonneg_right (by linarith) hb.le
      _ = _ := by unfold b; ring

theorem indexGap_block {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (h : IndexPath X i l M) (g : IndexPath Y i l N)
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    {K : ℕ} (ha : c ≤ M.trace.re) (hb : N.trace.re ≤ c^K)
    {n m : ℕ} (hg : indexCovered X Y n m) : K*m ≤ n := by
  have e : c^n ≤ c^(K*m) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ hc.le ha n).trans
      ((indexPath_covered h g (hx i).1 (hy i).1 hg).trans
        (pow_le_pow_left₀ (indexPath_bounds g hy).1 hb m))
  by_contra! hlt
  have hh := e.trans (pow_le_pow_of_le_one hc.le hc'.le (show n+1 ≤ K*m from hlt))
  rw [pow_succ] at hh
  exact (mul_lt_of_lt_one_right (pow_pos hc n) hc').not_ge hh

theorem indexGap_upper {K : ℕ} (hK : 0 < K) (hf : ∀ n m, F n m → K*m ≤ n) :
    (1:ℝ)/K ∈ upperBounds (eventualRates F) := by
  intro x hx
  refine eventual_le_block_bound ?_ hx.2
  rintro _ ⟨n,m,hn,h,rfl⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast hf n m h

theorem indexBit_amplify (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ] (K : ℕ) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∀ n m,
      indexCovered (indexBitX (σ := σ) t) (indexBitY t) n m → K*m ≤ n := by
  let d : ℝ := Fintype.card (σ → Bool)
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast Fintype.card_pos (α := σ → Bool)
  have hd' := zero_lt_one.trans_le hd
  obtain ⟨t,ht,ha,hb⟩ := indexGap_parameter hd
    (by positivity : 0 < 2*(Fintype.card (Option σ):ℝ)) K
  have ht' := ht.1
  have ht'' := sub_pos.mpr ht.2
  obtain ⟨l,M,N,h,g,hM,hN⟩ := indexDegree_gap (none : Option σ)
    (indexBitP_pos ht) (indexBitQ_pos ht)
    (by positivity : 0 < (1+t)/d) (by positivity : 0 < (1-t)/d)
    ⟨fun _ => false, indexBitP_high t⟩ (indexBitQ_le ht)
    (fun x => (indexBitQ_low t x).imp fun _ e => e.le)
  exact ⟨t,ht,fun _ _ u => indexGap_block (by positivity : 0 < 1/(2*d))
    (by rw [div_lt_one (by positivity)]; linarith) h g (indexBitX_state ht) (indexBitY_state ht)
    (ha.trans hM) (hN.trans hb) u⟩

end QuantumCommon
