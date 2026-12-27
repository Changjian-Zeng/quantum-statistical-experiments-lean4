import SubstatePowers

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon CongruentForms
open OrderFamily Filter Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1100000
variable {T : Type}

variable [Fintype T] [Nonempty T] {X Y : States T}

theorem substate_output (h : lowerTables X.val.val Y.val.val 1) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      ∃ Γ : CPTPMap (Fin n → X.val.val.D) (Fin n → Y.val.val.D), ∀ i,
        (Γ.apply (tensorPowerMat (X.val.val.val i) n)).PosDef ∧
        Γ.apply (tensorPowerMat (X.val.val.val i) n) ≤
          Real.exp (δ*n) • tensorPowerMat (Y.val.val.val i) n := by
  have ha := Real.one_lt_exp_iff.mpr (half_pos hd)
  have v := lower_beneath X.val Y.val h ha
  obtain ⟨c,hc,w⟩ := flat_growth (one_pos.trans ha) v
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt c ha
  filter_upwards [eventually_ge_atTop m] with n hn
  have hc' : c ≤ exp (δ/2)^n := hm.le.trans (pow_le_pow_right₀ ha.le hn)
  have k : c * exp (δ/2)^n ≤ exp (δ*n) := by
    apply (mul_le_mul_of_nonneg_right hc' (pow_pos (exp_pos _) n).le).trans
    rw [← Real.exp_nat_mul,← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  have a := (lower_law T).trans (w n)
    ((lower_law T).mul (flat_mono (mul_pos hc (pow_pos (one_pos.trans ha) n))
      (exp_pos _) k) (state Y.val ^ n))
  rw [← state_power,← state_power,magnify_eq] at a
  exact (show beneath (power X.val n) (magnify (power Y.val n) (exp_pos (δ*n))) from a)

end PacketSystems
