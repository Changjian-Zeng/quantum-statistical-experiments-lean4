import QuantumSpectral.SchattenBody
import QuantumSpectral.SplitTestScale
import QuantumSpectral.TensorMomentLog

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

variable {G : Space d} {r a : ℝ} {S T : Set (Space d)}

def interiorScore (G M : Space d) (r h : ℝ) : ℝ :=
  h*r - Real.log (schattenNorm (tilt G M h) (1/(1-h)))

def terminalScore (G M : Space d) (r : ℝ) : ℝ :=
  r - Real.log (opNorm (tilt G M 1))

def openValues (G M : Space d) (r : ℝ) : Set ℝ :=
  {a | a = 0 ∨ matPosRpow G 0 * M = M ∧
    ∃ h ∈ Ioo (0:ℝ) 1, a = interiorScore G M r h}

def closedValues (G M : Space d) (r : ℝ) : Set ℝ :=
  openValues G M r ∪ {a | matPosRpow G 0 * M = M ∧ a = terminalScore G M r}

theorem rate_level_iff (pg : G.PosSemidef) (pm : M ∈ flatStates d) (r a : ℝ) :
    a ≤ strongRate {M} {G} r ↔ ∃ b ∈ closedValues G M r, a ≤ b := by
  have pos : Positive.PositiveFamily {G} :=
    ⟨by rintro X rfl; exact pg,isCompact_singleton⟩
  have le : a ≤ strongRate {M} {G} r ↔
      Real.exp a • M ∈ bareRegion (flatStates d ∪ {Real.exp r • G}) := by
    rw [(Positive.strong_power pm pos r a).1,augmentedTests,image_singleton]
    exact ⟨fun e => ⟨pm.1.smul (Real.exp_pos a).le,e⟩,fun e => e.2⟩
  have tr : (Real.exp a • M).trace.re ≤ 1 ↔ a ≤ 0 := by
    rw [Matrix.trace_smul,pm.2,Complex.smul_re,smul_eq_mul,Complex.one_re,mul_one,Real.exp_le_one_iff]
  rw [le,single_dom_iff (pg.smul (Real.exp_pos r).le) (pm.1.smul (Real.exp_pos a).le),
    tr,split_endpoint_iff pg pm a r]
  have hs := moment_support_scale pg M a r
  constructor
  · rintro (ht|⟨s,t⟩|⟨h,hi,s,t⟩)
    · exact ⟨0,Or.inl (Or.inl rfl),ht⟩
    · exact ⟨_,Or.inr ⟨s,rfl⟩,t⟩
    · have e := hs.mpr s
      exact ⟨_,Or.inl (Or.inr ⟨e,h,hi,rfl⟩),(moment_log_iff pg pm e a r hi).mp t⟩
  · rintro ⟨b,(hb|⟨s,rfl⟩),le'⟩
    · rcases hb with rfl|⟨s,h,hi,rfl⟩
      · exact Or.inl le'
      exact Or.inr (Or.inr ⟨h,hi,hs.mp s,(moment_log_iff pg pm s a r hi).mpr le'⟩)
    · exact Or.inr (Or.inl ⟨s,le'⟩)

theorem closed_rate (pg : G.PosSemidef) (pm : M ∈ flatStates d) (r : ℝ) :
    IsGreatest (closedValues G M r) (strongRate {M} {G} r) := by
  have up : ∀ b ∈ closedValues G M r, b ≤ strongRate {M} {G} r :=
    fun b hb => (rate_level_iff pg pm r b).mpr ⟨b,hb,le_rfl⟩
  obtain ⟨b,hb,e⟩ := (rate_level_iff pg pm r _).mp le_rfl
  exact ⟨(le_antisymm (up b hb) e) ▸ hb,fun b hb => up b hb⟩

def familyValues (V : Space d → Space d → ℝ → Set ℝ)
    (S T : Set (Space d)) (r : ℝ) : Set ℝ :=
  {a | ∃ G ∈ bareRegion T, ∃ M ∈ S, a ∈ V G M r}

theorem family_maximum (hs : StateFamily S) (ht : StateFamily T) (cs : IsCompact S)
    (ct : IsCompact T) (r : ℝ) :
    IsGreatest (familyValues closedValues S T r) (sSup (oneRates S T r)) := by
  have best := (best_witness hs ht cs ct r).1
  constructor
  · obtain ⟨G,hg,e⟩ := best.1
    obtain ⟨M,hm,f⟩ := Positive.hardest_single hs (pos_of_bare hg) cs r
    refine ⟨G,hg,M,hm,?_⟩
    change strongRate S {G} r = _ at e
    rw [← e,f]
    exact (closed_rate hg.1 (hs.2 _ hm) r).1
  · rintro _ ⟨G,hg,M,hm,k⟩
    exact ((closed_rate hg.1 (hs.2 _ hm) r).2 k).trans
      ((point_rate_le hs (pos_of_bare hg) hm r).trans (best.2 ⟨G,hg,rfl⟩))

theorem family_convexity (ht : StateFamily T) (ct : IsCompact T) (r : ℝ) :
    (∀ S : Set (Space d), StateFamily S → IsCompact S →
      sSup (familyValues closedValues S T r) = strongRate S T r) ↔
      hull (schattenUnion T r) = schattenUnion T r := by
  simp only [← schatten_union_eq,← joint_single_equality ht ct]
  exact forall_congr' fun S => forall_congr' fun hs => forall_congr' fun cs =>
    by rw [(family_maximum hs ht cs ct r).csSup_eq]

end QuantumSpectral
