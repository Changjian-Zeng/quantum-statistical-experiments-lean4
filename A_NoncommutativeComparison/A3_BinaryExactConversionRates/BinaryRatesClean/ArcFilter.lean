import ArcSplit
import ArcWindow
import PerturbSlot
noncomputable section
namespace NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology


def Filters (X : Packet L) (η b : ℝ) : Prop :=
  ∀ n : ℕ, ∀ u : X.D → ℂ, star u ⬝ᵥ u = 1 →
    ∃ F : Sq ↥(typeSet X.D n),
      (F-effect (pureCoord n u))ᴴ * (F-effect (pureCoord n u)) ≤
        exp (-(b*n))^2 • (1:Sq ↥(typeSet X.D n)) ∧
      ∀ i, F * symAct (X.val i) n * Fᴴ ≤ exp (3*η*n) • symAct (X.val i) n

theorem arc_gain {A F : Sq D} (h : A.PosDef) (y : ℂ) {η : ℝ}
    (t : ‖y‖ ≤ exp η) (l : F * A * Fᴴ ≤ exp η • A) (n : ℕ) :
    (y^n • symAct F n) * symAct A n * (y^n • symAct F n)ᴴ ≤
      exp (3*η*n) • symAct A n := by
  have r := arc_scale _ (y^n) (perturb_power h (exp_pos _) l n)
  rw [smul_smul,norm_pow] at r
  refine r.trans (smul_le_smul_of_nonneg_right ?_ (symAct_posDef h n).posSemidef.nonneg)
  have e : exp (3*η*n) = (exp η ^ n)^2 * exp η ^ n := by
    rw [← exp_nat_mul,sq,← exp_add,← exp_add]; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) t n) 2) (by positivity)

theorem source_filters (X : Packet L) {η : ℝ} (he : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ Filters X η b := by
  obtain ⟨m,M,hm,hM,lo,hi⟩ := packet_interval X
  obtain ⟨δ,hd,r⟩ := perturb_slot hm hM he
  obtain ⟨q,b,hb,eq,pack⟩ := arc_window hd he
  refine ⟨b,hb,fun n u unit => ?_⟩
  obtain ⟨k,av⟩ := arc_entries (effect u) n q
  let V (i : Fin (k+1)) := q.eval (phaseAt i)^n •
    symAct (effect u + phaseAt i • (1 - effect u)) n
  rw [eq,one_pow,one_smul,sym_pure] at av
  have avg : arcAverage V = effect (pureCoord n u) := av
  rw [← avg]
  refine arc_split V (fun i => ‖phaseAt i - 1‖ < δ) (fun j => symAct (X.val j) n)
    (fun j => ((symPacket X n).hp j).posSemidef) _ _ (exp_pos _).le ?_ ?_
  · intro i h j
    exact arc_gain (X.hp j) _ (pack _ (phase_norm i)).1 (r unit (lo j) (hi j) _ h) n
  · intro i h
    exact phase_bound _ (perturb_unit unit (phase_norm i) n) ((pack _ (phase_norm i)).2 (le_of_not_gt h))
end NearForms
#print axioms NearForms.Filters
#print axioms NearForms.arc_gain
#print axioms NearForms.source_filters
