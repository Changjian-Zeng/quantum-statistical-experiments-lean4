import Tradeoff
import Entropy
import Zeros

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
namespace QCert
open Filter Set Topology

/-- The three optimization expressions, in the order of (179a-c). -/
def rawN (μ : ℝ) := ⨆ j : Below, ⨅ i : Below,
  (-paperD leftR leftS i + (gn i - gn j)*μ) / (-paperD rightR rightS j)
def rawM (μ : ℝ) := ⨅ j : Middle, ⨆ i : Middle,
  (petz leftR leftS i + ((i:ℝ)/(1-i:ℝ)-(j:ℝ)/(1-j:ℝ))*μ) / petz rightR rightS j
def rawP (μ : ℝ) := ⨆ j : Above, ⨅ i : Above,
  (paperD leftR leftS i + (gp i - gp j)*μ) / paperD rightR rightS j

theorem identifyN (μ : ℝ) : rawN μ = tradeoffNeg μ := by
  unfold rawN tradeoffNeg QRate.game
  apply congrArg iSup
  funext j
  apply congrArg iInf
  funext i
  rw [(neg_paper i).1,(neg_paper j).2]
  congr 1
  ring

theorem identifyM (μ : ℝ) : rawM μ = tradeoffMid μ := by
  unfold rawM tradeoffMid QRate.game
  apply congrArg iInf
  funext j
  apply congrArg iSup
  funext i
  simp only [xm,ym,pm,sub_mul,← add_sub_assoc]

theorem identifyP (μ : ℝ) : rawP μ = tradeoffPos μ := by
  unfold rawP tradeoffPos QRate.game
  apply congrArg iSup
  funext j
  apply congrArg iInf
  funext i
  rw [(pos_paper i).1,(pos_paper j).2,sub_mul,← add_sub_assoc]

theorem tradeoff_point (μ : ℝ) : 1 ≤ tradeoff leftKL μ := by
  have h := interval_tradeoff left_limit (abs_nonneg μ)
  let f := fun x : Set.Icc (-|μ|) |μ| => tradeoff leftKL (x:ℝ)
  have b : BddBelow (Set.range f) := by
    by_contra he
    have e : (⨅ i, f i) = 0 := Real.sInf_of_not_bddBelow he
    have hh : 1 ≤ (⨅ i, f i) := h
    rw [e] at hh
    norm_num at hh
  exact h.trans (ciInf_le b (⟨μ,neg_abs_le μ,le_abs_self μ⟩ : Set.Icc (-|μ|) |μ|))

theorem closed_tradeoff : closure (Set.range (tradeoff leftKL)) ⊆ Set.Ici (1:ℝ) := by
  apply closure_minimal _ isClosed_Ici
  rintro _ ⟨μ,rfl⟩
  exact tradeoff_point μ

def junction := leftKL/rightKL

theorem junction_gt : 1 < junction :=
  (one_lt_div endpoints_strict.1).mpr endpoints_strict.2

/-- At each missing junction, insert a lower bound, without claiming
    that it is the largest feasible value. -/
def floor30 (μ : ℝ) :=
  if μ = -leftKL ∨ μ = 0 then junction
  else if μ < -leftKL then rawN μ else if μ < 0 then rawM μ else rawP μ

theorem floor_point (μ : ℝ) : 1 ≤ floor30 μ := by
  unfold floor30
  split
  · exact junction_gt.le
  next h =>
    rw [identifyN,identifyM,identifyP]
    have hne := (not_or.mp h).1
    have e : (μ ≤ -leftKL) = (μ < -leftKL) := propext ⟨fun hle => lt_of_le_of_ne hle hne,le_of_lt⟩
    simpa only [tradeoff,e] using tradeoff_point μ

/-- At the two junctions use (88a) and the comparison in (186).
    Elsewhere use the three expressions (179a-c). -/
def Paper30 (r G H : ℝ → ℝ) : Prop :=
  G (-relative leftS leftR) = 0 ∧ H (-relative rightS rightR) = 0 ∧
  G 0 = -relative leftR leftS ∧ H 0 = -relative rightR rightS ∧
  (∀ μ : ℝ, μ = -relative leftS leftR ∨ μ = 0 →
    ∀ u : ℝ, 0 < u → G μ ≤ u * H (μ/u) → u ≤ r μ) ∧
  ∀ μ : ℝ, μ ≠ -relative leftS leftR → μ ≠ 0 →
    r μ = if μ < -relative leftS leftR then rawN μ else if μ < 0 then rawM μ else rawP μ

theorem junction_eq : junction * rightKL = leftKL :=
  div_mul_cancel₀ _ endpoints_strict.1.ne'

theorem dominates_floor {r G H : ℝ → ℝ} (h : Paper30 r G H) (μ : ℝ) :
    floor30 μ ≤ r μ := by
  unfold Paper30 at h
  rw [kl_reverse_left,kl_reverse_right,kl_forward_left,kl_forward_right] at h
  obtain ⟨hg,hh,hg0,hh0,hj,hreg⟩ := h
  unfold floor30
  split
  next he =>
    have p := zero_lt_one.trans junction_gt
    apply hj μ he junction p
    rcases he with rfl|rfl
    · have e : -leftKL / junction = -rightKL := by
        apply (div_eq_iff p.ne').mpr
        rw [neg_mul,mul_comm,junction_eq]
      rw [hg,e,hh,mul_zero]
    · rw [hg0,zero_div,hh0,mul_neg,junction_eq]
  next hn =>
    obtain ⟨h1,h2⟩ := not_or.mp hn
    exact (hreg μ h1 h2).ge

theorem paper30_lower {r G H : ℝ → ℝ} (h : Paper30 r G H) :
    1 ≤ ⨅ μ : Set.Icc (-decay) decay, r μ := by
  have : Nonempty (Set.Icc (-decay) decay) :=
    ⟨⟨0,neg_nonpos.mpr decay_pos.le,decay_pos.le⟩⟩
  exact le_ciInf fun μ => (floor_point μ).trans (dominates_floor h μ)

theorem gap30 {r G H : ℝ → ℝ} (h : Paper30 r G H) :
    limsup (QRate.best (imperfect (fun n => Real.exp (-decay*n)))) atTop <
      ⨅ μ : Set.Icc (-decay) decay, r μ :=
  exponential_output.trans_lt ((show (1:ℝ)/128 < 1 by norm_num).trans_le (paper30_lower h))

theorem gap34 :
    limsup (QRate.best (perfect leftR leftS rightR rightS)) atTop < ⨅ t, orderRatio t :=
  zero_gap.1.trans_lt (zero_gap.2.1.trans_le order_lower)

end QCert

#print axioms QCert.rawN
#print axioms QCert.rawM
#print axioms QCert.rawP
#print axioms QCert.identifyN
#print axioms QCert.identifyM
#print axioms QCert.identifyP
#print axioms QCert.tradeoff_point
#print axioms QCert.closed_tradeoff
#print axioms QCert.junction
#print axioms QCert.junction_gt
#print axioms QCert.floor30
#print axioms QCert.floor_point
#print axioms QCert.Paper30
#print axioms QCert.junction_eq
#print axioms QCert.dominates_floor
#print axioms QCert.paper30_lower
#print axioms QCert.gap30
#print axioms QCert.gap34
