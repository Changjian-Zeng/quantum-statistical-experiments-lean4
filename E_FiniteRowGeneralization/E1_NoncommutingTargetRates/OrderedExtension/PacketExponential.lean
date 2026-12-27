import CharacterAnchor

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon OrderFamily CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 550000
variable {T : Type} {F : System T → ℝ}


variable [Fintype T] [DecidableEq T] [Nonempty T]

theorem exponential_comparison {X Y : States T} {f : States T → ℝ} {c R : ℝ}
    (hf : Stable X f) (hc : c ≠ 0) (he : AffineRule (fun A => Real.exp (c * f A)))
    (lo : OrderFamily.lowerTables X.val.val Y.val.val R)
    (up : ∀ i, OrderFamily.upperTables i X.val.val Y.val.val R) :
    R * f Y ≤ f X := by
  let : Nonempty X.val.val.D := X.val.property
  let : Nonempty Y.val.val.D := Y.val.property
  obtain ⟨G,hp,hu,ha,hm,recG,inc,dec,_⟩ := real_character hf hc he
  rcases hc.lt_or_gt with neg|pos
  · obtain ⟨w,u,s,r⟩ := lower_packet hp hu ha hm (dec neg)
    have e := OrderFamily.lower_comparison lo r u s
    rw [packet_mass,packet_mass,recG,recG,Real.log_exp,Real.log_exp] at e
    exact le_of_mul_le_mul_left (by linarith) (neg_pos.mpr neg)
  have strict : 1 < G (mass X) := by
    rw [recG,hf.unit,mul_one]
    exact Real.one_lt_exp_iff.mpr pos
  obtain ⟨w,b,hb,s,n,r⟩ := upper_packet hp hu ha hm (inc pos) strict
  have e := OrderFamily.upper_comparison (up b) r hb s n
  rw [packet_mass,packet_mass,recG,recG,Real.log_exp,Real.log_exp] at e
  exact le_of_mul_le_mul_left (by linarith) pos

end PacketSystems.Lift
