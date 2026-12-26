import GaugeAction

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert Real BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    {T : Sq D} {s a : ℝ}

theorem gauge_scaled_iso {P : Matrix J D ℂ} (ha : 0 < a) (hp : Pᴴ*P = a • (1 : Sq D))
    (ht : T.PosSemidef) (hu : s < 1) :
    gauge s (P*T*Pᴴ) = a * gauge s T := by
  let r := (Real.sqrt a)⁻¹
  have e : r*r*a = 1 := by
    rw [show r = (Real.sqrt a)⁻¹ from rfl, ← mul_inv, Real.mul_self_sqrt ha.le,
      inv_mul_cancel₀ ha.ne']
  have g : (r • P)ᴴ * (r • P) = 1 := by
    rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,hp,
      smul_smul,smul_smul,e,one_smul]
  have b := gauge_iso g (ht.smul ha.le) hu
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_smul,
    e,one_smul,gauge_scale ha.le ht hu] at b
  exact b

omit [DecidableEq J] in
theorem lift_mass (D : Type) [Fintype D] [DecidableEq D] (z : J → ℂ)
    (hz : star z ⬝ᵥ z = (a:ℂ)) :
    (winLift (1:Sq D) z)ᴴ * winLift (1:Sq D) z = a • (1:Sq D) := by
  have eq (U : Sq D) : (winLift U z)ᴴ * winLift U z = a • (Uᴴ * U) := by
    ext i j : 1
    simp only [Matrix.mul_apply,conjTranspose_apply,winLift,Matrix.of_apply,
      Fintype.sum_prod_type,star_mul,Matrix.smul_apply,← Complex.coe_smul,smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hz,dotProduct,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.star_apply]
    ring
  simpa only [conjTranspose_one,Matrix.one_mul] using eq 1

omit [DecidableEq J] in
theorem apply_lift (X : Sq D) (Z : Sq J) (z : J → ℂ) :
    (X ⊗ₖ Z) * winLift (1:Sq D) z = winLift (1:Sq D) (Z *ᵥ z) * X := by
  ext ⟨i,u⟩ j : 1
  simp [Matrix.mul_apply,Fintype.sum_prod_type,winLift,Matrix.one_apply,
    ite_mul,mul_ite,Matrix.mulVec,dotProduct,mul_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem lift_mass_real (z : J → ℂ) :
    star z ⬝ᵥ z = ((jdGramSize z ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · exact jdGram_size_sq z
  · have e := (Matrix.PosSemidef.one : (1:Sq J).PosSemidef).dotProduct_mulVec_nonneg z
    rw [one_mulVec] at e
    exact (Complex.nonneg_iff.mp e).2.symm

theorem gauge_lift (X : Sq D) (Z : Sq J) (z : J → ℂ)
    (ha : 0 < jdGramSize (Z *ᵥ z)^2) (ht : T.PosSemidef) (hu : s < 1) :
    let P := winLift (1:Sq D) z
    gauge s ((X ⊗ₖ Z)*(P*T*Pᴴ)*(X ⊗ₖ Z)ᴴ) =
      jdGramSize (Z *ᵥ z)^2 * gauge s (X*T*Xᴴ) := by
  intro P
  have e : (X ⊗ₖ Z)*(P*T*Pᴴ)*(X ⊗ₖ Z)ᴴ =
      winLift (1:Sq D) (Z *ᵥ z) * (X*T*Xᴴ) * (winLift (1:Sq D) (Z *ᵥ z))ᴴ := by
    have f : (X ⊗ₖ Z) * P = winLift (1:Sq D) (Z *ᵥ z) * X := apply_lift X Z z
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,f,Matrix.mul_assoc _ Pᴴ,← conjTranspose_mul,
      f,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact gauge_scaled_iso ha (lift_mass D _ (lift_mass_real _))
    (ht.mul_mul_conjTranspose_same X) hu

omit [Fintype D] [DecidableEq D] in
theorem ket_norm (j : J) : star (Pi.single j (1:ℂ)) ⬝ᵥ Pi.single j (1:ℂ) = 1 := by
  simp [dotProduct,Pi.single_apply]

def prep (D : Type) [Fintype D] [DecidableEq D] (j : J) : CPTPMap D (D × J) :=
  kraus_channel (fun _ : Unit => winLift (1:Sq D) (Pi.single j 1)) (by
    rw [Fintype.sum_unique,winLift_gram _ (ket_norm j),conjTranspose_one,Matrix.one_mul])

theorem prep_apply (j : J) (T : Sq D) :
    (prep D j).apply T = winLift (1:Sq D) (Pi.single j 1) * T *
      (winLift (1:Sq D) (Pi.single j 1))ᴴ := by
  rw [prep,kraus_channel_apply,Fintype.sum_unique]

theorem gauge_prep (X : Sq D) (Z : Sq J) (j : J)
    (ha : 0 < ((Zᴴ*Z) j j).re) (ht : T.PosSemidef) (hu : s < 1) :
    gauge s ((X ⊗ₖ Z)*(prep D j).apply T*(X ⊗ₖ Z)ᴴ) =
      ((Zᴴ*Z) j j).re * gauge s (X*T*Xᴴ) := by
  have e : ((Zᴴ*Z) j j).re = jdGramSize (Z *ᵥ Pi.single j (1:ℂ))^2 := by
    rw [← jdGram_size_sq,← jdGram_pull]
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  rw [prep_apply,e]
  exact gauge_lift X Z _ (e ▸ ha) ht hu

end JointGrid
#print axioms JointGrid.gauge_scaled_iso
#print axioms JointGrid.lift_mass
#print axioms JointGrid.apply_lift
#print axioms JointGrid.lift_mass_real
#print axioms JointGrid.gauge_lift
#print axioms JointGrid.ket_norm
#print axioms JointGrid.prep
#print axioms JointGrid.prep_apply
#print axioms JointGrid.gauge_prep
