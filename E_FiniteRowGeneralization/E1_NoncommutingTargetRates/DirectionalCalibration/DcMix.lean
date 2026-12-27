import DcSeed
import DcStepChannel

namespace DirectionalCalibration
open QuantumCommon Matrix QCert BlockDiagMemory Filter Topology Finset
open scoped ComplexOrder MatrixOrder Kronecker
variable {T I J : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {X : T → Sq I} {Y V : T → Sq J}
local notation "Tag" => (Unit ⊕ T)
variable {m : T → Tag → ℝ} {u δ : ℝ} {Z : T → Sq J}
local notation "Miss" => (Matrix.single (Sum.inl () : Tag) (Sum.inl () : Tag) (1 : ℂ))
local notation "Mat" => (Matrix T T ℝ)

scoped notation "Win" => (fun {τ : Type} (p : τ → (Unit ⊕ τ) → ℝ) =>
  Matrix.of fun i j : τ => p i (Sum.inr j))

scoped notation "RowFix" => (fun {τ D : Type} [DecidableEq τ]
    (m : τ → (Unit ⊕ τ) → ℝ) (Y : τ → Sq D) (u δ : ℝ) (Z : τ → Sq D) (i : τ) =>
  diagLaw (m i) ⊗ₖ Y i +
    (diagLaw (Blend m u i) ⊗ₖ Y i - diagLaw (Blend m 0 i) ⊗ₖ Y i) +
    (1-δ) • (diagLaw (Blend m u i) ⊗ₖ Z i) -
    Blend m u i (Sum.inl ()) •
      (Matrix.single (Sum.inl () : Unit ⊕ τ) (Sum.inl () : Unit ⊕ τ) (1 : ℂ) ⊗ₖ (Y i - δ • Z i)))

scoped notation "ResetRows" => (fun {τ D : Type} [Fintype τ] [DecidableEq τ]
    (m : τ → (Unit ⊕ τ) → ℝ) (Y : τ → Sq D) (u δ : ℝ) (Z : τ → Sq D) =>
  QuantumCommon.reportMix (Win (Blend m u))⁻¹ (RowFix m Y u δ Z))

omit [Fintype T] in
theorem win_zero (m : T → Tag → ℝ) : Win (Blend m 0) = (1 : Mat) := by
  ext i j
  simp [Matrix.one_apply,eq_comm]

omit [Fintype T] in
theorem law_shift (m : T → Tag → ℝ) (u δ : ℝ) (i : T) :
    diagLaw (Blend m (u+δ) i) = diagLaw (Blend m u i) +
      δ • (diagLaw (m i) - diagLaw (Blend m 0 i)) := by
  ext a b
  simp [diagLaw,diagonal_apply,Complex.real_smul]
  split_ifs <;> push_cast <;> ring

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem row_identity (m : T → Tag → ℝ) (Y Z : T → Sq J) (u δ : ℝ)
    (h : IsUnit (Win (Blend m u)).det) (i : T) :
    let p := Blend m u
    let V := fun i => Y i - δ • Z i
    (1-δ) • (diagLaw (p i) ⊗ₖ V i) + δ • (p i (.inl ()) • (Miss ⊗ₖ V i) +
      ∑ t, (p i (.inr t) : ℂ) • ResetRows m Y u δ Z t) =
      diagLaw (Blend m (u+δ) i) ⊗ₖ Y i := by
  have hh : reportMix (Win (Blend m u)) (ResetRows m Y u δ Z) = RowFix m Y u δ Z := by
    rw [show ResetRows m Y u δ Z = reportMix (Win (Blend m u))⁻¹ (RowFix m Y u δ Z) from rfl,
      report_mix_mul,Matrix.mul_nonsing_inv _ h,report_mix_id]
  have hx : (∑ t, (Blend m u i (.inr t) : ℂ) • ResetRows m Y u δ Z t) =
      RowFix m Y u δ Z i := congrFun hh i
  dsimp only
  rw [hx,law_shift]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [kronecker_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Complex.real_smul,
    Complex.ofReal_sub,Complex.ofReal_one]
  ring

end DirectionalCalibration
