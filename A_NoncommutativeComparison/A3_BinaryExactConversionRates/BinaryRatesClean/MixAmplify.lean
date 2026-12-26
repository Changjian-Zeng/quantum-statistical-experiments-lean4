import DoubleStep
import PhaseRatePath
import PhaseRateBoost

noncomputable section
namespace ArcRates
open SlopeForms ArcForms CircleRead JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1700000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {ρ σ : Sq G} {d R : ℝ}

open scoped Kronecker

theorem mix_gain (hr : IsQuantumState ρ) (hs : IsQuantumState σ) (ne : ρ ≠ σ)
    {a b : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (lt : a < b) :
    ∃ n : ℕ, 0 < n ∧ plainBlocks (mixedTarget ρ σ a) (mixedTarget ρ σ b) n (n+1) := by
  obtain ⟨s,t,ps,pt,e⟩ := mix_between ρ σ ha hb lt
  let T := firstMix ρ σ a
  let A := T + t • σ
  obtain ⟨u,hu,q⟩ := double_base (firstMix_state hr hs ha) hs (firstMix_distinct ne ha) pt
  obtain ⟨k,hk⟩ := exists_nat_gt (1/u)
  have pk : (0:ℝ) < (k:ℝ)+1 := by positivity
  have l : 1/u ≤ (k:ℝ)+1 := hk.le.trans (le_add_of_nonneg_right zero_le_one)
  have p : 1/((k:ℝ)+1) ≤ u := (div_le_iff₀ pk).mpr
    ((div_le_iff₀ hu).mp l |>.trans_eq (mul_comm _ _))
  have first (c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) u) : residual T σ A 1 c :=
    emit_double (q c hc)
  have r := (even_extension (mixed_state hr hs ha)
    (first _ ⟨by positivity,p⟩) (first 0 ⟨le_rfl,hu.le⟩) k).1
  unfold residual at r
  rw [mul_one_div,div_self pk.ne',sub_self,zero_smul,sub_zero] at r
  refine ⟨k*2+1, Nat.succ_pos _, emit_finish (mixed_state hr hs ha) (mixed_state hr hs hb) ?_⟩
  change Emits (binaryRows T σ) _ (tensorPowerMat σ _) (tensorPowerMat (firstMix ρ σ b) _)
  rw [e,tensor_scaled]
  exact emit_scale r (pow_pos ps _)

def innerUnit (Z : Fin 2 → Sq I) (ρ σ : Sq G) : Prop :=
  ∀ b ∈ Set.Ioo (0:ℝ) 1, ∀ r : ℝ, 0 ≤ r → r < 1 →
    EventuallyFloor (plainBlocks Z (mixedTarget ρ σ b)) r

def aboveUnit (Z : Fin 2 → Sq I) (ρ σ : Sq G) : Prop :=
  ∀ b ∈ Set.Ioo (0:ℝ) 1, ∃ r : ℝ, 1 < r ∧
    EventuallyFloor (plainBlocks Z (mixedTarget ρ σ b)) r

variable (hz : ∀ i, IsQuantumState (Z i))
    (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
include hz hr hs

theorem mix_above (h : innerUnit Z ρ σ) : aboveUnit Z ρ σ := by
  intro b hb
  by_cases ne : ρ = σ
  · have e : mixedTarget ρ σ b 0 = mixedTarget ρ σ b 1 := by
      change firstMix ρ σ b = σ
      rw [ne, firstMix, ← add_smul, sub_add_cancel, one_smul]
    exact ⟨2,one_lt_two,0,fun n _ => repeated_blocks hz (mixed_state hr hs hb) e n _⟩
  obtain ⟨a,p,l⟩ := exists_between hb.1
  have ha : a ∈ Set.Ioo (0:ℝ) 1 := ⟨p,l.trans hb.2⟩
  obtain ⟨n,hn,y⟩ := mix_gain hr hs ne ha hb l
  exact boost_above hz (mixed_state hr hs ha) (mixed_state hr hs hb)
    (h a ha) hn (Nat.lt_succ_self _) y

end ArcRates
#print axioms ArcRates.mix_gain
#print axioms ArcRates.innerUnit
#print axioms ArcRates.aboveUnit
#print axioms ArcRates.mix_above
