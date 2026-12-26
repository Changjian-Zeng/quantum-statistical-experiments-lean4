import QuantumSpectral.Sandwich
import QuantumSpectral.TraceSum

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
structure Blocks (A : Mat ι) where
  size : ℕ
  wt : Fin size → ℝ
  proj : Fin size → Mat ι
  nn : ∀ i, 0 ≤ wt i
  hp : ∀ i, Proj (proj i)
  orth : ∀ i j, i ≠ j → proj i * proj j = 0
  eq : A = synth wt proj

variable {A B : Mat ι} (E : Blocks A) (F : Blocks B)

abbrev Points := Fin E.size × Fin F.size
def weight (p : Points E F) := (E.proj p.1 * F.proj p.2).trace.re
def leftMass (p : Points E F) := E.wt p.1 * weight E F p
def rightMass (p : Points E F) := F.wt p.2 * weight E F p

def total (u v : ℝ) : ℝ :=
  ∑ p : Points E F, min (u * leftMass E F p) (v * rightMass E F p)

omit [DecidableEq ι] in
theorem weight_nn (p : Points E F) : 0 ≤ weight E F p := by
  apply trace_pos (E.hp _)
  have z := Matrix.posSemidef_conjTranspose_mul_self (F.proj p.2)
  rwa [(F.hp _).1, (F.hp _).2] at z

omit [DecidableEq ι] in
theorem total_eq (u v : ℝ) :
    total E F u v = cost (fun i => u * E.wt i) (fun i => v * F.wt i) E.proj F.proj := by
  rw [total, Fintype.sum_prod_type, cost]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [leftMass, rightMass, ← mul_assoc]
  have mono : Monotone (fun t : ℝ => t * weight E F (i,j)) :=
    fun _ _ h => mul_le_mul_of_nonneg_right h (weight_nn _ _ _)
  exact mono.map_min.symm

theorem weighted_synth (u : ℝ) (T : Mat ι) :
    (synth (fun i => u * E.wt i) E.proj * T).trace.re = u * (A*T).trace.re := by
  have e : (A*T).trace.re = ∑ i, E.wt i * (E.proj i*T).trace.re :=
    (congrArg (fun X : Mat ι => (X*T).trace.re) E.eq).trans (synth_trace _ _ _)
  simp only [e, synth_trace, Finset.mul_sum, mul_assoc]

theorem weighted_lower {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (T : Mat ι) (ht : Eff T) :
    total E F u v ≤ 2 * (u * (A*(1-T)).trace.re + v * (B*T).trace.re) := by
  rw [total_eq, ← weighted_synth E, ← weighted_synth F, ← risk, risk_synth _ _ _ _ E.hp F.hp]
  exact lower _ _ _ _ (fun i => mul_nonneg hu (E.nn i)) (fun j => mul_nonneg hv (F.nn j))
    E.hp F.hp E.orth F.orth T ht

theorem weighted_upper {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ T : Mat ι, Eff T ∧ u * (A*(1-T)).trace.re + v * (B*T).trace.re ≤ 4 * total E F u v := by
  obtain ⟨T,ht,h⟩ := upper (fun i => u * E.wt i) (fun j => v * F.wt j) E.proj F.proj
    (fun i => mul_nonneg hu (E.nn i)) (fun j => mul_nonneg hv (F.nn j))
    E.hp F.hp E.orth F.orth
  refine ⟨T,ht,?_⟩
  rw [total_eq, ← weighted_synth E, ← weighted_synth F]
  exact h

end QuantumSpectral
