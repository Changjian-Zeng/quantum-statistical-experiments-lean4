import OrderContraction
import OrderWeighted
import RayTraceBound

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real
open JointGrid CongruentForms SingleSign RegularBridge ArcFamily ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 550000

variable {L : Type} [Fintype L] {f : Packet L → ℝ} {c : L → ℝ}

theorem Reading.reindex (_r : Reading c f) (d : Forward f ∨ Backward f)
    {P Q : Packet L} (e : P.D ≃ Q.D) (he : ∀ i, (Q.val i).submatrix e e = P.val i) :
    f P = f Q := by
  refine unitary_value d P Q (permute e)ᴴ (by rw [conjTranspose_conjTranspose,permute_coiso])
    (by rw [conjTranspose_conjTranspose,permute_iso]) (fun i => ?_)
  rw [← he,← permute_sandwich,← Matrix.mul_assoc,← Matrix.mul_assoc,permute_iso,Matrix.one_mul]

theorem Reading.unit (r : Reading c f) : f (Packet.one L) = 1 := by
  have h : scalarInput (fun _ : L => 0) = Packet.one L := by
    unfold Packet.one scalarInput packetOf
    congr 1
    simp
  rw [← h,r.scalar]
  simp

theorem Reading.tensor (r : Reading c f) (d : Forward f ∨ Backward f) (X : Packet L) (n : ℕ) :
    f (X.tensor n) = f X ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,← r.unit]
    let e := Equiv.ofUnique (Fin 0 → X.D) Unit
    refine r.reindex d e (fun i => ?_)
    change (1:Sq Unit).submatrix e e = tensorPowerMat (X.val i) 0
    rw [submatrix_one_equiv,tensor_zero]
  | succ n ih =>
    have h : f (X.tensor (n+1)) = f (X.prod (X.tensor n)) :=
      r.reindex d (splitFirst X.D n) (fun i => (split_tensor (X.val i) n).symm)
    rw [h,r.mul,ih,pow_succ']

variable [DecidableEq L] {b : L}

def radius (b : L) (f : Packet L → ℝ) (X : Packet L) := f (mirror b X)

theorem Peak.radius_scale (r : Peak c f) (b : L) (X : Packet L)
    (a : L → ℝ) (p : ∀ i, 0 < a i) :
    radius b f (stretchBy a p X) =
      exp (∑ i, log (a i) * mirrorCoeff b c i) * radius b f X := by
  let P := (scalarInput (fun i => log (a i))).prod X
  let Q := stretchBy a p X
  let e := Equiv.punitProd X.D
  have link (i : L) : (Q.val i).submatrix e e = P.val i := by
    change (a i • X.val i).submatrix e e = (exp (log (a i)) • (1:Sq Unit)) ⊗ₖ X.val i
    rw [exp_log (p i),smul_kronecker]
    ext ⟨u,j⟩ ⟨v,k⟩ : 1
    rw [submatrix_apply,Matrix.smul_apply,Matrix.smul_apply,kronecker_apply,
      Subsingleton.elim u v,Matrix.one_apply_eq,one_mul]
    rfl
  have hi := permute_iso e
  have co := permute_coiso e
  have u : radius b f Q = radius b f P := by
    apply unitary_value (.inr r.mono) _ _ (permute e) hi co
    apply mirror_unitary b Q.hp P.hp (permute e) hi co
    intro i
    rw [← link i]
    change permute e * (a i • X.val i) = (a i • X.val i).submatrix e e * permute e
    rw [← permute_sandwich,Matrix.mul_assoc _ (permute e)ᴴ,hi,Matrix.mul_one]
  change radius b f Q = _
  rw [u]
  unfold P radius
  rw [mirror_prod,r.mul,mirror_scalar,r.scalar,mirror_weight]

theorem Peak.top (r : Peak c f) (hb : c b = 1) : TopLaw (radius b f) := by
  refine ⟨fun X h => r.pos _ h,?_,?_,?_,?_⟩
  · have m : scalarInput (fun _ : L => 0) = Packet.one L := by
      unfold scalarInput packetOf Packet.one
      congr 1
      simp
    unfold radius
    rw [← m,mirror_scalar,show mirrorLog b (fun _ => 0) = fun _ => 0 by
      funext i; simp [mirrorLog],m,r.unit]
  · intro X Y _ _
    unfold radius
    rw [mirror_sum,r.join]
  · intro X Y _ _
    unfold radius
    rw [mirror_prod,r.mul]
  intro X _ a ha
  rw [r.radius_scale,← Finset.mul_sum,mirror_degree,hb,mul_one,exp_log ha]

theorem Peak.ignore (r : Peak c f) (hb : 0 < c b) (hs : ∑ i, c i = 0)
    {I : Type} [Fintype I] [DecidableEq I] {X Y : L → Sq I}
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (le : ∀ i, i ≠ b → X i ≤ Y i) :
    radius b f (packetOf X hx) ≤ radius b f (packetOf Y hy) := by
  obtain ⟨u,v⟩ := RayForms.trace_dominate (hx b).posSemidef (hy b)
  let t := ((Y b)⁻¹ * X b).trace.re + 1
  have hp : 0 < t := add_pos_of_nonneg_of_pos u one_pos
  have e : radius b f (stretchBy (anchorFactor b t) (anchorFactor_pos b hp) (packetOf Y hy)) =
      radius b f (packetOf Y hy) := by
    rw [r.radius_scale,Finset.sum_eq_single b]
    · simp [mirrorCoeff,hs]
    · intro i _ hi
      simp [anchorFactor,hi]
    simp
  rw [← e]
  apply r.bound.mirror_order hb hx (fun i => (hy i).smul (anchorFactor_pos b hp i))
  intro i
  by_cases h : i = b
  · rw [h,anchorFactor,ite_eq_left rfl]
    exact v.trans (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right one_pos.le)
      (hy b).posSemidef.nonneg)
  rw [anchorFactor,ite_eq_right h,one_smul]
  exact le i h

theorem Peak.compressed (r : Peak c f) (b : L) (X : Packet L) (n : ℕ) :
    radius b f (mirror b (compress X n)) = f X ^ n := by
  rw [radius,mirror_twice,← r.tensor (.inr r.mono)]
  exact le_antisymm (r.mono _ _ (compress_exact X n).1) (r.mono _ _ (compress_exact X n).2)

end OrderFamily
