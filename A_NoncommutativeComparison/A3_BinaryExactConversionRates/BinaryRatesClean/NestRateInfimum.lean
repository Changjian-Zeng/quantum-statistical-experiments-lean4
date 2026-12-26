import NestRateLimit
import NestRateSingle
import NestEqualLower

noncomputable section
namespace NestTensor
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped ENNReal MatrixOrder ComplexOrder Kronecker
open CatalystCenterPetz (asymptoticRateOf)
set_option maxHeartbeats 1800000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
open NestCompact NestOrder
variable (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {r : ℝ}

theorem weak_spectrum (hr : 0 < r) :
    ENNReal.ofReal r ≤ weakValue X (Y 0) (Y 1) ↔
    ∀ f : M → ℝ≥0∞, Gauge R f → LowerRow f →
      ENNReal.ofReal r * f (pack hy) ≤ f (pack hx) := by
  rw [weak_physical hx hy,le_iInf_iff]
  constructor
  · intro h f hf l
    refine (mul_le_mul_right (lower_le l _) _).trans ?_
    rw [limitRead, ENNReal.mul_iSup]
    exact iSup_le fun d => (all_exact experiment _ _ hr).mp (h d) _ hf
  · intro h d
    apply (all_exact experiment _ _ hr).mpr
    intro f hf
    have a : f (smooth (pack hy) d) ≤ limitRead f (pack hy) :=
      le_iSup (fun e => f (smooth (pack hy) e)) d
    exact (mul_le_mul_right a _).trans ((h _ (limit_law hf) (limit_lower hf)).trans (limit_le hf _))

def ratios {K : Type*} (a b : K → ℝ≥0∞) : Set ℝ≥0∞ :=
  {v | ∃ k : K, a k ≠ ⊤ ∧ 0 < b k ∧ v = a k / b k}

theorem below_ratios {K : Type*} (a b : K → ℝ≥0∞) (hr : 0 < r) :
    ENNReal.ofReal r ≤ sInf (ratios a b) ↔ ∀ k, ENNReal.ofReal r * b k ≤ a k := by
  constructor
  · intro g k
    by_cases q : a k = ⊤
    · rw [q]; exact le_top
    rcases eq_or_ne (b k) 0 with h|h
    · simp [h]
    have e := g.trans (sInf_le (s:=ratios a b)
      (a:=a k / b k) ⟨k,q,pos_iff_ne_zero.mpr h,rfl⟩)
    by_cases t : b k = ⊤
    · rw [t,ENNReal.div_top] at e
      exact ((ENNReal.ofReal_pos.mpr hr).not_ge e).elim
    exact (ENNReal.le_div_iff_mul_le (.inl h) (.inl t)).mp e
  · intro h
    apply le_sInf
    rintro _ ⟨k,q,bk,rfl⟩
    by_cases t : b k = ⊤
    · have g := h k
      rw [t,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne'] at g
      exact (q (top_unique g)).elim
    exact (ENNReal.le_div_iff_mul_le (.inl bk.ne') (.inl t)).mpr (h k)

theorem by_rates {s t : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 < r → (ENNReal.ofReal r ≤ s ↔ ENNReal.ofReal r ≤ t)) : s = t := by
  have a (p q : ℝ≥0∞) (v : ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ p → ENNReal.ofReal r ≤ q) :
      p ≤ q := by
    by_contra! l
    obtain ⟨z,g,f⟩ := exists_between l
    have e := ENNReal.ofReal_toReal (f.trans_le le_top).ne
    have pos := ENNReal.ofReal_pos.mp (show 0 < ENNReal.ofReal z.toReal from
      (bot_le.trans_lt g).trans_eq e.symm)
    exact g.not_ge (e.ge.trans (v _ pos (e.le.trans f.le)))
  exact le_antisymm (a _ _ fun r hr => (h r hr).mp) (a _ _ fun r hr => (h r hr).mpr)

abbrev FullSet := {f : M → ℝ≥0∞ // Gauge R f}
abbrev RegularSet := {f : M → ℝ≥0∞ // Gauge R f ∧ LowerRow f}

theorem ordinary_infimum : asymptoticRateOf (plainBlocks X Y) =
    sInf (ratios (fun f : FullSet => f.val (pack hx)) (fun f => f.val (pack hy))) := by
  apply by_rates
  intro r hr
  rw [exact_spectrum hx hy hr,below_ratios _ _ hr]
  exact ⟨fun h k => h _ k.property,fun h f g => h ⟨f,g⟩⟩

theorem regular_infimum : weakValue X (Y 0) (Y 1) =
    sInf (ratios (fun f : RegularSet => f.val (pack hx)) (fun f => f.val (pack hy))) := by
  apply by_rates
  intro r hr
  rw [weak_spectrum hx hy hr,below_ratios _ _ hr]
  exact ⟨fun h k => h _ k.property.1 k.property.2,fun h f g l => h ⟨f,g,l⟩⟩

theorem single_infimum (ne : X 0 ≠ X 1) (h : compatible X Y) :
    weakValue X (Y 0) (Y 1) =
    sInf (ratios (fun k : Family (pack hx) => limitRead (readout k) (pack hx))
      (fun k => limitRead (readout k) (pack hy))) := by
  apply by_rates
  intro r hr
  rw [single hx hy ne h hr,below_ratios _ _ hr]

end NestTensor
#print axioms NestTensor.weak_spectrum
#print axioms NestTensor.ratios
#print axioms NestTensor.below_ratios
#print axioms NestTensor.by_rates
#print axioms NestTensor.FullSet
#print axioms NestTensor.RegularSet
#print axioms NestTensor.ordinary_infimum
#print axioms NestTensor.regular_infimum
#print axioms NestTensor.single_infimum
