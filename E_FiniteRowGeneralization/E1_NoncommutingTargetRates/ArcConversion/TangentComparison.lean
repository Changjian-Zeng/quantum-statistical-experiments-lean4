import TangentPower

noncomputable section
namespace PacketSystems
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid JointLift CongruentForms RegularBridge PinnedRates OrderFamily
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2100000

variable {L : Type} {b : L} {Z Y : States L} {η : ℝ}

variable {D : Packet L → ℝ} {M q : ℝ}

theorem tangent_step [Fintype L] [DecidableEq L] (r : Tangent b D)
    (g : Gains b D q) (hq : 0 ≤ q) (hm : 0 ≤ M) (hp : 0 < η) (n : ℕ)
    (v : ∀ i, (many Y n).val.val.val b ≤ exp (M*n) • (many Y n).val.val.val i)
    (w : Repaired b (many Z n).val.val (many Y n).val.val (η*n) η) :
    (n:ℝ) * D Y.val.val ≤ (n:ℝ) * D Z.val.val + (η*n+2) * q + η * (M*n) * q := by
  obtain ⟨A,F,z,ha,hf,hpA,p,l,hz,eq,f,k⟩ := w
  let : Nonempty (many Y n).val.val.D := (many Y n).val.property
  have u := r.block g hq ha (many Y n).val.val.hp ((many Y n).property b)
    hpA (add_sub_cancel _ _) (mul_nonneg hp.le (Nat.cast_nonneg n))
    (fun i _ => l i) (fun i => (sub_le_self _ (ha b).posSemidef.nonneg).trans (v i))
    hf hz eq (fun i _ => f i) (many Z n).val.val k
  rw [← tangent_many r Y n,← tangent_many r Z n]
  exact u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right p (mul_nonneg hm (Nat.cast_nonneg n))) hq))

theorem tangent_limit {x y : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ M)
    (h : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n : ℕ in atTop,
      (n:ℝ) * y ≤ (n:ℝ) * x + (η*n+2) * q + η * (M*n) * q) :
    y ≤ x := by
  by_contra! e
  have d : 0 < (M+2)*q+1 := by positivity
  obtain ⟨η,hη,p⟩ := exists_between (lt_min zero_lt_one (div_pos (sub_pos.mpr e) d))
  obtain ⟨a,k⟩ := lt_min_iff.mp p
  obtain ⟨n,l,v,u⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/η))).and (h η hη a))).exists
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr l
  have t := mul_lt_mul_of_pos_right ((lt_div_iff₀ d).mp k) pn
  have g := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp v) hq
  linarith only [u,t,g,mul_pos hη pn]

theorem tangent_substate [Fintype L] (r : Tangent b D)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∃ Γ : CPTPMap (Fin n → Z.val.val.D) (Fin n → Y.val.val.D), ∀ i,
        (Γ.apply (tensorPowerMat (Z.val.val.val i) n)).PosDef ∧
        Γ.apply (tensorPowerMat (Z.val.val.val i) n) ≤
          Real.exp (δ*n) • tensorPowerMat (Y.val.val.val i) n) :
    D Y.val.val ≤ D Z.val.val := by
  classical
  obtain ⟨q,hq,g⟩ := r.anchor_gain
  obtain ⟨M,hm,v⟩ := tangent_bound Y b
  apply tangent_limit hq hm
  intro η hp hu
  filter_upwards [output_repair (Z := Z) (Y := Y) b h hp hu] with n w
  exact tangent_step r g hq hm hp n (v n) w

end PacketSystems
