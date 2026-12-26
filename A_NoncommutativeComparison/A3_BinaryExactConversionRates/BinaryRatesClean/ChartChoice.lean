import ChartTensor

noncomputable section
namespace JointGrid
open WordFixed Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2600000

variable {I D O L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype O] [DecidableEq O] {Z : Fin 2 → Sq I} {k : ℕ}

theorem iso_across {A : L → Sq D} {B : L → Sq O} {w : L → ℝ} (hw : OpenPowers w)
    {P : Matrix O D ℂ} (hp : Pᴴ * P = 1) (h : ∀ i, B i * P = P * A i) :
    Across w A B := by
  let Φ : CPTPMap D O := {
    krausLen := 1
    kraus := fun _ => P
    trace_preserving := by rw [Fintype.sum_unique,hp] }
  refine ⟨Φ,?_⟩
  intro i J fj dj T ht
  let Q := (1:Sq J) ⊗ₖ P
  let X := (1:Sq J) ⊗ₖ A i
  let Y := (1:Sq J) ⊗ₖ B i
  have hq : Qᴴ * Q = 1 := by
    rw [show Q = (1:Sq J) ⊗ₖ P from rfl,conjTranspose_kronecker,conjTranspose_one,
      ← mul_kronecker_mul,hp,Matrix.one_mul,one_kronecker_one]
  have eq : Y * Q = Q * X := by
    simp only [Y,Q,X,← mul_kronecker_mul,h]
  have act : (amp J Φ).apply T = Q * T * Qᴴ := by
    rw [amp_sum]
    change (∑ _ : Fin 1, Q * T * Qᴴ) = _
    rw [Fintype.sum_unique]
  have red : Y * (Q * T * Qᴴ) * Yᴴ = Q * (X * T * Xᴴ) * Qᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,eq,Matrix.mul_assoc _ Qᴴ,
      ← conjTranspose_mul,eq,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [mul_zero,Real.exp_zero,one_mul,act,red,
    gauge_iso hq (ht.mul_mul_conjTranspose_same X) (hw i).2.1]
  exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩

theorem chart_cover (u v : WordFixed.Charts Z) : v.H * (v.Hᴴ * u.H) = u.H := by
  have a := meet_columns v.common u.common.2.2.1 u.common.2.2.2.1
  have b := congrArg (fun M => M * u.H) a
  simpa only [Matrix.mul_assoc,u.hi,Matrix.mul_one] using b

theorem chart_across (u v : WordFixed.Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (hk : 2 ≤ k) : Across (powerAt k) (factorAt u k) (factorAt v k) := by
  let P := v.Hᴴ * u.H
  have a : v.H * P = u.H := chart_cover u v
  have b : u.H * Pᴴ = v.H := by
    simpa only [P,conjTranspose_mul,conjTranspose_conjTranspose] using chart_cover v u
  have hp : Pᴴ * P = 1 := by
    rw [show Pᴴ = u.Hᴴ * v.H by simp only [P,conjTranspose_mul,conjTranspose_conjTranspose],
      Matrix.mul_assoc,a,u.hi]
  apply iso_across (slots_open hk) hp
  intro l
  let A := u.form l.1 (powerAt k l)
  let B := v.form l.1 (powerAt k l)
  have pa : 0 ≤ A := u.form_pos hz _ _
  have e : B = P * A * Pᴴ := by
    unfold A B
    rw [v.form_restore hz,u.form_restore hz,← b,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have sqr := CFC.sqrt_sq _ ((CFC.sqrt_nonneg A).posSemidef.mul_mul_conjTranspose_same P).nonneg
  rw [sq,Matrix.mul_assoc,← Matrix.mul_assoc Pᴴ,← Matrix.mul_assoc Pᴴ,hp,
    Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc P (CFC.sqrt A),
    CFC.sqrt_mul_sqrt_self A pa] at sqr
  change CFC.sqrt B * P = P * CFC.sqrt A
  rw [e,sqr,Matrix.mul_assoc,hp,Matrix.mul_one]

theorem chart_choice (u v : WordFixed.Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    {k : ℕ} (hk : 2 ≤ k) {f : Packet (Slots k) → ℝ} (rd : Reading (powerAt k) f) :
    f (chartPacket u hz hk) = f (chartPacket v hz hk) :=
  rd.equal ⟨chart_across u v hz hk,chart_across v u hz hk⟩

end JointGrid
#print axioms JointGrid.iso_across
#print axioms JointGrid.chart_cover
#print axioms JointGrid.chart_across
#print axioms JointGrid.chart_choice
