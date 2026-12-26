import SplitWeights
import PowerBlocks

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

variable {s : ℝ} {X : Sq D} {Y : Sq O} {W : Sq F}
    {Φ : CPTPMap (D ⊕ F) (O ⊕ F)}

def statistic (s : ℝ) (A : Sq D) (H : Sq (I × D)) : ℝ :=
  powSum s (((1:Sq I) ⊗ₖ A) * H * ((1:Sq I) ⊗ₖ A)ᴴ)

theorem statistic_nonneg {T : Sq (I × D)} (ht : T.PosSemidef) (s : ℝ) (X : Sq D) :
    0 ≤ statistic s X T :=
  powSum_nonneg (ht.mul_mul_conjTranspose_same _) s

omit [DecidableEq I] [DecidableEq D] in
theorem permute_form (e : I ≃ D) (A T : Sq D) :
    A.submatrix e e * T.submatrix e e * (A.submatrix e e)ᴴ =
      (A * T * Aᴴ).submatrix e e := by
  rw [Matrix.submatrix_mul_equiv _ _ _ e,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv _ _ _ e]

theorem input_form {T : Sq (I × D)} {Z : Sq (I × F)}
    (ht : T.PosSemidef) (hz : Z.PosSemidef) :
    let e := Equiv.prodSumDistrib I D F
    statistic s (fromBlocks X 0 0 W) ((fromBlocks T 0 0 Z).submatrix e e) =
      statistic s X T + statistic s W Z := by
  intro e
  unfold statistic
  rw [split_weight,permute_form e,split_diagonal]
  have a := ht.mul_mul_conjTranspose_same ((1:Sq I) ⊗ₖ X)
  have b := hz.mul_mul_conjTranspose_same ((1:Sq I) ⊗ₖ W)
  rw [powSum_permute e (split_pos a b),powSum_blocks a b]

theorem output_form {H : Sq (I × (O ⊕ F))} (hh : H.PosSemidef) (hu : s < 1) :
    let f := (Equiv.prodSumDistrib I O F).symm
    let G := H.submatrix f f
    Signed s (statistic s Y G.toBlocks₁₁ + statistic s W G.toBlocks₂₂)
      (statistic s (fromBlocks Y 0 0 W) H) := by
  intro f G
  let A := (1:Sq I) ⊗ₖ Y
  let B := (1:Sq I) ⊗ₖ W
  let K := fromBlocks A 0 0 B
  have a := ((hh.submatrix f).mul_mul_conjTranspose_same K)
  have p := pinch_power a hu
  change Signed s (powSum s (K * G * Kᴴ).toBlocks₁₁ + powSum s (K * G * Kᴴ).toBlocks₂₂)
    (powSum s (K * G * Kᴴ)) at p
  obtain ⟨l,r⟩ := split_sandwich A B G
  rw [l,r] at p
  unfold statistic
  rw [split_weight]
  have e : G.submatrix f.symm f.symm = H := by
    ext i j : 1
    simp [G]
  have u := permute_form f.symm K G
  rw [e] at u
  erw [u,powSum_permute f.symm a]
  exact p

theorem pair_test (h : Full Φ (fromBlocks X 0 0 W) (fromBlocks Y 0 0 W) s 0)
    (hu : s < 1) {T : Sq (I × D)} {Z : Sq (I × F)}
    (ht : T.PosSemidef) (hz : Z.PosSemidef) :
    Signed s (statistic s Y ((liftCP I (splitL Φ)).apply T + (liftCP I (splitU Φ)).apply Z)
      + statistic s W ((liftCP I (splitR Φ)).apply T + (liftCP I (splitV Φ)).apply Z))
      (statistic s X T + statistic s W Z) := by
  let e := Equiv.prodSumDistrib I D F
  have a := (split_pos ht hz).submatrix e
  have p := h I _ a
  rw [mul_zero,exp_zero,one_mul] at p
  have b := (amp I Φ).apply_posSemidef a
  have q := (signed_gauge_iff (b.mul_mul_conjTranspose_same _)
    (a.mul_mul_conjTranspose_same _) hu).mp p
  have v := (output_form (Y:=Y) (W:=W) b hu).trans q
  obtain ⟨l,r⟩ := split_amp Φ T Z
  rw [l,r] at v
  rw [← input_form ht hz]
  exact v

end JointLift
#print axioms JointLift.statistic
#print axioms JointLift.statistic_nonneg
#print axioms JointLift.permute_form
#print axioms JointLift.input_form
#print axioms JointLift.output_form
#print axioms JointLift.pair_test
