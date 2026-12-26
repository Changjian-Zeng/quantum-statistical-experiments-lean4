import QuantumCommon.SingularPairPure

/-! The shorted operator tensors even at singular inputs. For positive
lengths the same-scale order test also reflects to one copy. -/
namespace QuantumCommon
open Matrix QCert Real
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A B P W : Sq I}

theorem short_power (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hp : P.PosSemidef) (hAP : (A-P).PosSemidef)
    (hBP : ∃ t : ℝ, (tiltRow B t-P).PosSemidef)
    (ep : P.trace.re = commonProfile A B 0) (n : ℕ) :
    (tpow A n - tpow P n).PosSemidef ∧
    (∃ t : ℝ, (tiltRow (tpow B n) t - tpow P n).PosSemidef) ∧
    (tpow P n).trace.re = commonProfile (tpow A n) (tpow B n) 0 := by
  obtain ⟨t,ht⟩ := hBP
  refine ⟨tpow_mono hp hAP n,⟨n*t,?_⟩,?_⟩
  · rw [← tiltRow_tpow]
    exact tpow_mono hp ht n
  · rw [tpow_trace_re hp,ep,profile_tpow ha hb n ⟨le_rfl,zero_le_one⟩]

theorem short_power_iff {y : ℝ} (hy : 0 < y) (hw : W.PosSemidef)
    (hb : B.PosSemidef) {n : ℕ} (hn : 0 < n) :
    (tpow B n - ((y^n:ℝ):ℂ) • tpow W n).PosSemidef ↔ (B - (y:ℂ) • W).PosSemidef := by
  rw [scaled_tpow_order_iff hy hw hb n hn,mul_div_cancel_left₀ _
    (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0),exp_log hy]

end QuantumCommon
