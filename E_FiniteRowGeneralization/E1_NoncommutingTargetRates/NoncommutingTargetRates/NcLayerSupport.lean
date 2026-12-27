import NcLayerChannel
import NcManySupport

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.Operator
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {m : ℕ} {D R S T : Type} [Fintype D] [Fintype R] [DecidableEq R]
    [Fintype S] [Fintype T] [DecidableEq T] {P : Matrix T T ℝ}

omit [DecidableEq T] in
theorem layer_support (Q : Type) [Fintype Q] [DecidableEq Q] (u : U)
    (γ : ℝ) (q : T → ℝ) (p : T → S → ℝ) (A : T → S → Super m U R Unit) :
    ManySupport m U Q R Unit * choiOnPairs (ActionMap (FloorMix Q u γ q p A)) =
      choiOnPairs (ActionMap (FloorMix Q u γ q p A)) := by
  have he (i j) : FloorSupport m U Q R * FloorChoi (ExtendSlots (LiftSlot Q u) (A i j)) =
      FloorChoi (ExtendSlots (LiftSlot Q u) (A i j)) := by
    have h := floor_lift_support Q u (A i j)
    conv_lhs => arg 2; rw [← h]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,floor_power_idem,h]
  apply many_unit_support
  rw [action_grid,floor_mix_choi]
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_sum,(floor_power_fixed m U Q R γ).1,he]

theorem layer_carries (F : Sq (Space m (U ⊕ Q) R) →ₗ[ℂ] Sq (Space m (U ⊕ Q) Unit))
    (hf : QCert.channel F) (hk : ManySupport m U Q R Unit * choiOnPairs F = choiOnPairs F)
    {V : Sq (U ⊕ Q)} (hv : V*V = V) (hu : V * FloorP U Q = FloorP U Q)
    {Z : Sq (Space m (U ⊕ Q) R)} (hz : ManySpace m R V * Z = Z) :
    ManySpace m Unit V * F Z = F Z := by
  obtain ⟨Φ,hΦ⟩ := (channel_iff_kraus _).mp hf
  have he : Φ.toCPMap.toLinearMap = F := LinearMap.ext hΦ
  rw [← he] at hk
  rw [← hΦ]
  exact many_cp_support Φ.toCPMap hk hv hu hz

end NoncommutingTargetRates
