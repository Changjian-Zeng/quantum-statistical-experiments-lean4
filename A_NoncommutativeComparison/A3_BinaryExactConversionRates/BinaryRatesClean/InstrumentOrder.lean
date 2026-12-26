import InstrumentBound
import SubmulBound
import SymSubmul
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1000000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
variable [Nonempty J] {s : J → L → ℝ} {r : J → ℝ} {k : J → ℕ}

theorem radius_majorant (h : Ordinary c g) (X : Packet L) {y : ℝ}
    (hy : symRadius c g X < y) :
    ∃ k : ℕ, ∀ n : ℕ, g (symPacket X n) ≤ ((n:ℝ)+1)^k * (y^(∑ i,c i))^n :=
  submul_bound (fun _ => value_nonneg h _) (sym_zero h X) (sym_submul h X)
    (rpow_pos_of_pos ((sym_nonneg h X).trans_lt hy) _) (sym_above h X hy)

theorem radius_growth (h : Ordinary c g) {X : Packet L} {x : ℝ} (hx : SymGrowth c g X x) :
    symRadius c g X = x := by
  refine le_antisymm ?_ ((sym_maximum h X).2 ⟨hx.1,fun n _ => (hx.2 n).1⟩)
  exact growth_limit (k:=Fintype.card X.D) (sym_nonneg h X) hx.1 h.degree
    (fun n hn => ((sym_maximum h X).1.2 n hn).trans (hx.2 n).2)

theorem instrument_order (h : Ordinary c g) (X : Packet L) (Y : J → Packet L)
    (U : ∀ j, Matrix (Y j).D X.D ℂ) (hs : ∀ j i, 0 < s j i)
    (hv : Covers g (∑ j, (U j)ᴴ * U j))
    (le : ∀ j i, U j * X.val i * (U j)ᴴ ≤ s j i • (Y j).val i) :
    symRadius c g X ≤ ∑ j, weightFactor c (s j) * symRadius c g (Y j) := by
  let Q := ∑ j, weightFactor c (s j)
  let B := ∑ j, weightFactor c (s j) * symRadius c g (Y j)
  have l : Tendsto (fun u : ℝ => B + Q*u) (𝓝[>] 0) (𝓝 (B + Q*0)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousWithinAt
  rw [mul_zero,add_zero] at l
  apply ge_of_tendsto l
  filter_upwards [self_mem_nhdsWithin] with u hu
  have pos (j : J) : symRadius c g (Y j) < symRadius c g (Y j) + u := lt_add_of_pos_right _ hu
  choose k up using fun j => radius_majorant h (Y j) (pos j)
  have a := instrument_compare h X Y U hs hv le
    (fun j => (sym_nonneg h (Y j)).trans (pos j).le) up
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul] at a
  exact a

end CongruentForms
#print axioms CongruentForms.radius_majorant
#print axioms CongruentForms.radius_growth
#print axioms CongruentForms.instrument_order
