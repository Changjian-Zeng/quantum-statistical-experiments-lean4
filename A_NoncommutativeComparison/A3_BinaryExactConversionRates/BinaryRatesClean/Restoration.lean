import ArcFilter
import BranchFilter
import FrameRates
import FrameSequence
import PerturbBound
import RepeatLocal
noncomputable section
namespace NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology


theorem local_frame (h : Ordinary c g) [Nonempty X.D] [Nonempty Y.D]
    {z η b B K θ : ℝ} (gap : exp (z+6*η) * symRadius c g Y ≤ symRadius c g X)
    (filt : Filters X η B) (hB : 0 < B) (dec : 3*b ≤ B) (bw : b ≤ η) (k : K*θ ≤ b)
    {n : ℕ} (p : LocalRays c X Y z K θ n) : GoodFrame c g X n b := by
  intro x hx
  have unit : star x ⬝ᵥ x = 1 := by rw [contact_dot,hx,Complex.ofReal_one]
  have ux : star (pureCoord n x) ⬝ᵥ pureCoord n x = 1 := by
    rw [contact_dot,pure_length x hx n,Complex.ofReal_one]
  obtain ⟨U,s,hu,nn,order,cost,mass⟩ := p x hx
  obtain ⟨F,err,hf⟩ := filt n x unit
  have ha := (exp_pos _).trans mass
  obtain ⟨f,eq,v⟩ := branch_filter h X Y n U s nn order F ha (exp_pos _) hf
  have z1 : exp (-(B*n)) ≤ 1 := exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
  obtain ⟨l,u⟩ := perturb_gram hu ux rfl ha err (exp_pos _).le z1
  have bd := frame_error dec k mass
  have ps : (0 : Sq ↥(typeSet X.D n)) ≤ 1 := zero_le_one
  refine ⟨f,?_⟩
  dsimp only
  rw [eq,v,ordinary_symmetric_top h X]
  exact ⟨(smul_le_smul_of_nonneg_right (neg_le_neg bd) ps).trans l,
    u.trans (smul_le_smul_of_nonneg_right bd ps),
    frame_value ((radius_pos_iff h Y).mpr ‹_›) gap bw k mass cost⟩

theorem restores (h : Ordinary c g) : Restores c g := by
  intro X Y hx hy z hz K hK p
  obtain ⟨η,he,gap⟩ := frame_gap hz ((radius_pos_iff h Y).mpr hy)
  obtain ⟨B,hB,filt⟩ := source_filters X he
  let b := min η (B/3)
  have hb : 0 < b := lt_min he (by positivity)
  let θ := min 1 (b/K)
  have t : 0 < θ := lt_min one_pos (div_pos hb hK)
  have k : K*θ ≤ b := (le_div_iff₀' hK).mp (min_le_right _ _)
  have dec : 3*b ≤ B := (le_div_iff₀' (by norm_num : (0:ℝ) < 3)).mp (min_le_right _ _)
  obtain ⟨m,hm,w⟩ := p θ t (min_le_left _ _)
  exact sequence_of_frames h X hb m hm fun n hn =>
    local_frame h gap filt hB dec (min_le_left _ _) k (repeat_local w n hn)

theorem layer_threshold (h : Ordinary c g) (X Y : Packet L)
    [Nonempty X.D] [Nonempty Y.D] {z : ℝ}
    (hz : exp z < symRadius c g X / symRadius c g Y) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ FixedLayers c X Y (exp z) θ :=
  layer_choice h (restores h) X Y hz

end NearForms
#print axioms NearForms.local_frame
#print axioms NearForms.restores
#print axioms NearForms.layer_threshold
