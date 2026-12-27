import LiftDerivation
import CharacterExtension
import OrderScalar

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 2500000
variable {T : Type} {X : States T}

open JointGrid OrderFamily CongruentForms

theorem packet_derivative {i : T} {D : System T → ℝ}
    (h : ∀ A B, D (A*B) = totalMass A i * D B + totalMass B i * D A)
    (X Y : Packet T) : packetRead D (X.prod Y) =
      rowTrace i X * packetRead D Y + rowTrace i Y * packetRead D X := by
  cases isEmpty_or_nonempty X.D with
  | inl z =>
    let : IsEmpty (X.prod Y).D := inferInstanceAs (IsEmpty (X.D × Y.D))
    have e : rowTrace i X = 0 := by
      rw [rowTrace,show X.val i = 0 from Subsingleton.elim _ _,trace_zero,Complex.zero_re]
    rw [packet_zero,packet_zero D X,e,zero_mul,mul_zero,zero_add]
  | inr nx =>
    cases isEmpty_or_nonempty Y.D with
    | inl z =>
      let : IsEmpty (X.prod Y).D := inferInstanceAs (IsEmpty (X.D × Y.D))
      have e : rowTrace i Y = 0 := by
        rw [rowTrace,show Y.val i = 0 from Subsingleton.elim _ _,trace_zero,Complex.zero_re]
      rw [packet_zero,packet_zero D Y,e,zero_mul,mul_zero,zero_add]
    | inr ny =>
      rw [packet_value D (X.prod Y) (nx.elim fun x => ny.map (Prod.mk x)),
        packet_value D X nx,packet_value D Y ny]
      exact h (state ⟨X,nx⟩) (state ⟨Y,ny⟩)

variable [Fintype T] [Nonempty T] {f : States T → ℝ}

theorem affine_tangent (hf : Stable X f) (he : AffineRule f) :
    ∃ i : T, ∃ D : Packet T → ℝ, Tangent i D ∧
      ∀ Y : States T, D Y.val.val = f Y := by
  obtain ⟨i,D,ha,hm,hb,hw,hy⟩ := linear_derivation hf he
  refine ⟨i,packetRead D,⟨packet_add ha,packet_derivative hm,packet_backward hb,?_⟩,fun Y => ?_⟩
  · intro t
    rw [packet_value D _ (inferInstanceAs (Nonempty Unit))]
    exact hw _ (Real.exp_pos _)
  rw [packet_mass,hy]

theorem affine_weights (hf : Stable X f) (he : AffineRule f) :
    ∃ i : T, ∃ D : Packet T → ℝ, Tangent i D ∧
      (∀ Y : States T, D Y.val.val = f Y) ∧
      ∃ c : T → ℝ, (∀ j, 0 ≤ c j) ∧ c i = 0 ∧ ∀ x : T → ℝ,
        D (scalarInput x) = Real.exp (x i) * ∑ j, (x i - x j) * c j := by
  obtain ⟨i,D,r,h⟩ := affine_tangent hf he
  exact ⟨i,D,r,h,r.scalar⟩

end PacketSystems.Lift
