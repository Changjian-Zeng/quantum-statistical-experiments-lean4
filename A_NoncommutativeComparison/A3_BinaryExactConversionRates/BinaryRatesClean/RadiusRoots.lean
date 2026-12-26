import NewtonMoments
import NewtonBound
import InstrumentOrder
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 550000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

variable {Z : Packet L} {A : ℕ → Packet L} {u : ℕ → ℂ} {y : Z.D → ℝ}

def SymMoments (g : Packet L → ℝ) (Z : Packet L) (u : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, ((n:ℝ)+1) * g (symPacket Z (n+1)) =
    ∑ k ∈ Finset.range (n+1), ((g Z : ℂ)^(k+1)*u (k+1)).re * g (symPacket Z (n-k))

theorem growth_from_roots [Nonempty Z.D] (h : Ordinary c g)
    (a : RootValues g Z A u y) (m : SymMoments g Z u) :
    SymGrowth c g Z (peak y ^ (∑ i, c i)⁻¹) := by
  have p := (peak_pos a.pos).le
  refine ⟨rpow_nonneg p _, fun n => ?_⟩
  rw [← rpow_mul p, inv_mul_cancel₀ h.degree.ne',rpow_one]
  exact recurrence_bound (b:=fun k => ((g Z : ℂ)^k*u k).re) p (sym_zero h Z) (fun i => value_nonneg h (symPacket Z i))
    (root_moment_bounds a) m n

theorem identify_radius [Nonempty Z.D] (h : Ordinary c g)
    (a : RootValues g Z A u y) (m : SymMoments g Z u) :
    symRadius c g Z ^ (∑ i, c i) = peak y := by
  rw [radius_growth h (growth_from_roots h a m),← rpow_mul (peak_pos a.pos).le,
    inv_mul_cancel₀ h.degree.ne',rpow_one]

theorem radius_from_cycles [Nonempty Z.D] (h : Ordinary c g)
    (e : EndRows Z A) (a : NewtonData (seriesOf g Z A) u) (b : CycleValues u)
    (m : SymMoments g Z u) :
    ∃ y : Z.D → ℝ, RootValues g Z A u y ∧ symRadius c g Z ^ (∑ i,c i) = peak y ∧
      symRadius c g Z ^ (∑ i,c i) ≤ g Z ∧
      g Z ≤ (Fintype.card Z.D : ℝ) * symRadius c g Z ^ (∑ i,c i) := by
  obtain ⟨x,hx⟩ := ordinary_roots h e a b
  have q := identify_radius h hx m
  exact ⟨x,hx,q,by rw [q]; exact hx.estimate.2⟩

end CongruentForms
#print axioms CongruentForms.SymMoments
#print axioms CongruentForms.growth_from_roots
#print axioms CongruentForms.identify_radius
#print axioms CongruentForms.radius_from_cycles
