import VectorConclusion
import Mathlib.Analysis.MeanInequalities
noncomputable section
namespace TargetForms
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

def enlarged (θ : ℝ) (c : L → ℝ) : Option L → ℝ
  | none => 1-θ
  | some i => θ * degreePart c i

def augmented (X Y : Packet L) : Option L → Sq (X.D × Y.D)
  | none => 1
  | some i => (X.val i)ᵀ ⊗ₖ (Y.val i)⁻¹

omit [Fintype L] in
theorem augmented_pos (X Y : Packet L) (i : Option L) : (augmented X Y i).PosDef := by
  cases i with
  | none => exact Matrix.PosDef.one
  | some i => exact (X.hp i).transpose.kronecker (Y.hp i).inv

variable {θ : ℝ}

theorem enlarged_law (h : Ordinary c g) (ht : 0 < θ) (hu : θ ≤ 1) :
    (∀ i, 0 ≤ enlarged θ c i) ∧ ∑ i, enlarged θ c i = 1 := by
  obtain ⟨nn,t⟩ := degree_parts h.nonneg h.degree
  constructor
  · rintro (_|i)
    · exact sub_nonneg.mpr hu
    · exact mul_nonneg ht.le (nn i)
  · rw [Fintype.sum_option]
    simp only [enlarged,← Finset.mul_sum,t,mul_one]
    ring

theorem slot_mass {n : ℕ} (w : Atom c X Y n) (θ : ℝ) :
    w.mass θ = ∏ i, (Option.elim i w.b w.s) ^ enlarged θ c i := by
  rw [Fintype.prod_option,Atom.mass,weightFactor]
  simp only [enlarged,Option.elim_none,Option.elim_some]
  congr 1
  classical
  induction Finset.univ (α := L) using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have a := Real.rpow_nonneg (w.nn i) (degreePart c i)
    have b : 0 ≤ ∏ j ∈ s, w.s j ^ degreePart c j :=
      Finset.prod_nonneg fun j _ => Real.rpow_nonneg (w.nn j) _
    rw [Finset.prod_insert h,Finset.prod_insert h,Real.mul_rpow a b,ih,
      ← Real.rpow_mul (w.nn i),mul_comm (degreePart c i)]

def tilted (p t : L → ℝ) (n : ℕ) (i : L) : ℝ := p i * exp (n * t i)

def weightedSum (p t : L → ℝ) (G : L → Sq D) (n : ℕ) : Sq (Fin n → D) :=
  ∑ i, tilted p t n i • tensorPowerMat (G i) n

theorem tilt_product (p t : L → ℝ) (e : ∑ i, p i * t i = 0) (n : ℕ) :
    ∏ i, exp ((n:ℝ) * t i) ^ p i = 1 := by
  have a (i : L) : exp ((n:ℝ) * t i) ^ p i = exp ((n:ℝ) * (p i * t i)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  simp_rw [a]
  rw [← Real.exp_sum,← Finset.mul_sum,e,mul_zero,Real.exp_zero]

theorem tilt_mean (p t : L → ℝ) (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (e : ∑ i, p i * t i = 0) (n : ℕ) (x : L → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∏ i, x i ^ p i ≤ ∑ i, tilted p t n i * x i := by
  have a := Real.geom_mean_le_arith_mean_weighted Finset.univ p
    (fun i => exp ((n:ℝ)*t i) * x i) (fun i _ => hn i) hs
    (fun i _ => mul_nonneg (exp_pos _).le (hx i))
  simp only [Real.mul_rpow (exp_pos _).le (hx _),Finset.prod_mul_distrib,
    tilt_product p t e n,one_mul] at a
  simpa only [tilted,mul_assoc] using a
end TargetForms
#print axioms TargetForms.enlarged
#print axioms TargetForms.augmented
#print axioms TargetForms.augmented_pos
#print axioms TargetForms.enlarged_law
#print axioms TargetForms.slot_mass
#print axioms TargetForms.tilted
#print axioms TargetForms.weightedSum
#print axioms TargetForms.tilt_product
#print axioms TargetForms.tilt_mean
