import PinOrdBase

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter Topology
open JointGrid SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1600000

variable {L : Type} {w : L → ℝ} {f : Packet L → ℝ} {X Y : Packet L}

theorem through_unitary (w : L → ℝ) (U : Matrix Y.D X.D ℂ) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (h : ∀ i, U * X.val i = Y.val i * U) : Through w X Y := by
  let K := fun _ : Unit => U
  have hk : ∑ j, (K j)ᴴ * K j = 1 := by simp [K,hu]
  refine ⟨kraus_channel K hk,?_⟩
  intro i
  constructor
  · intro _
    rw [kraus_channel_apply,Fintype.sum_unique]
    have d : U * ((X.val i)ᴴ*X.val i) = ((Y.val i)ᴴ*Y.val i)*U := by
      rw [(X.hp i).isHermitian.eq,(Y.hp i).isHermitian.eq,← Matrix.mul_assoc,h,
        Matrix.mul_assoc,h,← Matrix.mul_assoc]
    change U * ((X.val i)ᴴ*X.val i)⁻¹ * Uᴴ ≤ ((Y.val i)ᴴ*Y.val i)⁻¹
    rw [form_inv_unitary (plus_gram_pos (X.hp i)) (plus_gram_pos (Y.hp i)) d,
      Matrix.mul_assoc,hv,Matrix.mul_one]
  intro hi I _ _ T ht
  let V := (1:Sq I) ⊗ₖ U
  let A := (1:Sq I) ⊗ₖ X.val i
  let B := (1:Sq I) ⊗ₖ Y.val i
  have hv : Vᴴ * V = 1 := by
    simp only [V,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      Matrix.one_mul,hu,one_kronecker_one]
  have e : B * V = V * A := by
    simp only [B,V,A,← mul_kronecker_mul,Matrix.one_mul,h i]
  have k : (amp I (kraus_channel K hk)).apply T = V * T * Vᴴ := by
    ext ⟨a,x⟩ ⟨b,y⟩ : 1
    rw [amp_apply,kraus_channel_apply]
    have p := congrArg (fun M => M x y) (amp_isometry_block U T a b)
    simpa only [K,V,Fintype.sum_unique,Matrix.submatrix_apply] using p.symm
  have c : B * (V * T * Vᴴ) * Bᴴ = V * (A * T * Aᴴ) * Vᴴ := by
    have q := congrArg Matrix.conjTranspose e
    rw [conjTranspose_mul,conjTranspose_mul] at q
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e]
    simp only [Matrix.mul_assoc,q]
  rw [mul_zero,exp_zero,one_mul,k,c,gauge_iso hv (ht.mul_mul_conjTranspose_same A) hi]
  exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩

theorem ClosedReading.unitary (r : ClosedReading w f) (U : Matrix Y.D X.D ℂ)
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (h : ∀ i, U * X.val i = Y.val i * U) : f X = f Y := by
  refine le_antisymm (r.mono (through_unitary w U hu hv h)) (r.mono (through_unitary w Uᴴ ?_ ?_ ?_))
  · rw [conjTranspose_conjTranspose,hv]
  · rw [conjTranspose_conjTranspose,hu]
  · intro i
    have e := congrArg Matrix.conjTranspose (h i)
    rw [conjTranspose_mul,conjTranspose_mul,(X.hp i).isHermitian.eq,(Y.hp i).isHermitian.eq] at e
    exact e.symm

theorem ClosedReading.reindex (r : ClosedReading w f) (e : X.D ≃ Y.D)
    (he : ∀ i, (Y.val i).submatrix e e = X.val i) : f X = f Y := by
  refine r.unitary (permute e)ᴴ (by rw [conjTranspose_conjTranspose,permute_coiso])
    (by rw [conjTranspose_conjTranspose,permute_iso]) (fun i => ?_)
  rw [← he,← permute_sandwich,← Matrix.mul_assoc,← Matrix.mul_assoc,
    permute_iso,Matrix.one_mul]

theorem ClosedReading.scale (r : ClosedReading w f) (x : L → ℝ) (X : Packet L) :
    f (shiftBy w x X) = f (lineTest w x) * f X := by
  rw [← r.mul]
  symm
  refine r.reindex (Equiv.punitProd X.D) (fun i => ?_)
  change (exp (-w i * x i / 2) • X.val i).submatrix
    (Equiv.punitProd X.D) (Equiv.punitProd X.D) =
      (exp (-w i * x i / 2) • (1:Sq Unit)) ⊗ₖ X.val i
  rw [smul_kronecker]
  ext ⟨u,a⟩ ⟨v,b⟩ : 1
  rw [submatrix_apply,Matrix.smul_apply,Matrix.smul_apply,kronecker_apply,
    Subsingleton.elim u v,Matrix.one_apply_eq,one_mul]
  rfl

theorem ClosedReading.line_add (r : ClosedReading w f) (x y : L → ℝ) :
    f (lineTest w (x+y)) = f (lineTest w x) * f (lineTest w y) := by
  rw [← r.scale]
  refine r.reindex (Equiv.refl Unit) (fun i => ?_)
  change exp (-w i*x i/2) • (exp (-w i*y i/2) • (1:Sq Unit)) =
    exp (-w i*(x i+y i)/2) • (1:Sq Unit)
  rw [smul_smul,← exp_add,mul_add,add_div]

theorem ClosedReading.line_mono (r : ClosedReading w f) {x y : L → ℝ} (le : x ≤ y) :
    f (lineTest w x) ≤ f (lineTest w y) := by
  apply r.mono
  refine ⟨CPTPMap.id Unit,fun i => ?_⟩
  change Step (CPTPMap.id Unit) (exp (-w i*x i/2) • (1:Sq Unit))
    (exp (-w i*y i/2) • (1:Sq Unit)) (w i)
  constructor
  · intro hs
    rw [hs,associated_line,associated_line,CPTPMap.id_apply]
    exact smul_le_smul_of_nonneg_right (exp_le_exp.mpr (le i)) (Matrix.PosDef.one.posSemidef.nonneg)
  intro hu
  have h := (full_self (exp (-w i*x i/2) • (1:Sq Unit)) (w i)).mono (sub_nonneg.mpr (le i))
  have t := (full_scale hu).mpr h
  rw [smul_smul,← exp_add,show -w i*(y i-x i)/2 + -w i*x i/2 = -w i*y i/2 by ring] at t
  exact t

end PinOrd
#print axioms PinOrd.through_unitary
#print axioms PinOrd.ClosedReading.unitary
#print axioms PinOrd.ClosedReading.reindex
#print axioms PinOrd.ClosedReading.scale
#print axioms PinOrd.ClosedReading.line_add
#print axioms PinOrd.ClosedReading.line_mono
