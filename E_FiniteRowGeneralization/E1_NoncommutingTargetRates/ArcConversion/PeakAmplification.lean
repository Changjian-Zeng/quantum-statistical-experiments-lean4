import PeakOrder
noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid CongruentForms SingleSign RegularBridge ArcFamily ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000
open PacketSystems WindowBridge
variable {L : Type} {P Q R : Input L}

theorem raised {M : Type*} [RowCompare.Products M] {S : M → M → Prop}
    (a : RowCompare.Compatible S) {x y z : M} (h : S (x*z) (y*z)) (n : ℕ) :
    S (x ^ n * z) (y ^ n * z) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact a.refl _
  | succ n ih =>
    have e := a.mul h (x ^ n)
    have g := a.mul ih y
    rw [show x*z*x^n=x^(n+1)*z by rw [pow_succ];ac_rfl,
      show y*z*x^n=x^n*z*y by ac_rfl] at e
    rw [show y^n*z*y=y^(n+1)*z by rw [pow_succ];ac_rfl] at g
    exact a.trans e g

variable [Fintype L] [DecidableEq L] {c : L → ℝ} {f : Packet L → ℝ} {b : L}

theorem Peak.dimension (r : Peak c f) (hb : c b = 1) (hs : ∑ i, c i = 0)
    (h : beneath P Q) :
    radius b f P.val ≤ (Fintype.card Q.val.D : ℝ) * radius b f Q.val := by
  obtain ⟨T,t⟩ := h
  let H := packetOf (fun i => T.apply (P.val.val i)) (fun i => (t i).1)
  have a := r.return_bound hb hs (P:=P.val) (Q:=H) Q.property ⟨T,fun _ => rfl⟩
  exact a.trans (mul_le_mul_of_nonneg_left
    (r.ignore (show 0 < c b by rw [hb];exact one_pos) hs H.hp Q.val.hp (fun i _ => (t i).2))
    (Nat.cast_nonneg _))

theorem Peak.amplify (r : Peak c f) (hb : c b = 1) (hs : ∑ i, c i = 0)
    (h : RowCompare.cancel lower (state P) (state Q)) :
    radius b f P.val ≤ (Fintype.card Q.val.D : ℝ) * radius b f Q.val := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨Z,rfl⟩ := state_surj L z
  let a := (Fintype.card Q.val.D : ℝ)
  let d := (Fintype.card Z.val.D : ℝ)
  have hq : 0 < a := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr Q.property)
  have hu : 0 < a * radius b f Q.val := mul_pos hq (r.pos _ Q.property)
  have hz' : 0 < radius b f Z.val := r.pos _ Z.property
  by_contra! g
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt d ((one_lt_div hu).mpr g)
  rw [div_pow,lt_div_iff₀ (pow_pos hu _),mul_pow] at hn
  have e := raised (lower_law L) hz n
  rw [← state_power,← state_power,← state_join,← state_join] at e
  have t := r.dimension hb hs (P:=PacketSystems.join (power P n) Z) (Q:=PacketSystems.join (power Q n) Z) e
  change radius b f ((P.val.tensor n).prod Z.val) ≤
    (Fintype.card ((Fin n → Q.val.D) × Z.val.D) : ℝ) *
    radius b f ((Q.val.tensor n).prod Z.val) at t
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at t
  unfold radius at t
  rw [mirror_prod,mirror_prod,mirror_tensor,mirror_tensor,r.mul,r.mul,
    r.tensor (.inr r.mono),r.tensor (.inr r.mono)] at t
  have z := mul_lt_mul_of_pos_right hn hz'
  rw [show d * (a^n * radius b f Q.val ^ n) * radius b f Z.val =
    a^n * d * (radius b f Q.val ^ n * radius b f Z.val) by ring] at z
  exact z.not_ge t

end OrderFamily
