import NestRateGauge
import DivergenceBarycenter

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

variable {M : Type*} [AddCommMonoid M] {P : Law M} (p : Process P) (u : M)

def system : System (p.domain u) where
  unit := 0
  ref := p.unit u
  prod := (· + ·)
  pow := fun x n => n • x
  step := p.moves u
  drop := (p.inside u).drop
  prepare := p.universal u
  erase := by
    intro x
    simpa using (p.inside u).join ((p.inside u).drop x) ((p.inside u).refl (p.unit u))
  attach := fun _ _ h => (p.inside u).join h ((p.inside u).refl _)
  repeatStep := by intros; simpa

def boundary := extremePoints ℝ (normalized (p.moves u) (p.unit u))

theorem panel_convex : Convex ℝ (normalized P u) := by
  intro f hf g hg a b ha hb hab
  simp only [normalized,mem_ofPred_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine ⟨by rw [hf.1,hg.1]; linarith, fun x => add_nonneg (mul_nonneg ha (hf.2.1 x))
    (mul_nonneg hb (hg.2.1 x)),fun x y => ?_,fun x y h => ?_⟩
  · rw [hf.2.2.1,hg.2.2.1]
    ring
  · exact add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2 x y h) ha)
      (mul_le_mul_of_nonneg_left (hg.2.2.2 x y h) hb)

theorem boundary_test (x y : p.domain u) {r : ℝ} (hr : 0 < r)
    (supply : ∃ n : ℕ, p.moves u (n • x) (p.unit u)) :
    ENNReal.ofReal r ≤ rate (system p u) x y ↔
      ∀ k ∈ boundary p u, r * k y ≤ k x := by
  change ENNReal.ofReal r ≤ NestOrder.span (p.moves u) x y ↔ _
  rw [(p.inside u).test (p.universal u) supply hr]
  constructor
  · exact fun h k hk => h ⟨k,hk.1⟩
  intro h k
  let C := {f : p.domain u → ℝ | r * f y ≤ f x}
  have cv : Convex ℝ C := by
    intro f hf g hg a b ha hb _
    change r * (a * f y + b * g y) ≤ a * f x + b * g x
    linarith [mul_le_mul_of_nonneg_left (show r * f y ≤ f x from hf) ha,
      mul_le_mul_of_nonneg_left (show r * g y ≤ g x from hg) hb]
  have cl : IsClosed C := isClosed_le (continuous_const.mul (continuous_apply y)) (continuous_apply x)
  have e : closure (convexHull ℝ (boundary p u)) ⊆ C :=
    closure_minimal (convexHull_min (fun {_} hf => h _ hf) cv) cl
  rw [boundary,closure_convexHull_extremePoints (isCompact_iff_compactSpace.mpr (p.compact u))
    (panel_convex _)] at e
  exact e k.property

theorem threshold_eq {a b : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 < r → (ENNReal.ofReal r ≤ a ↔ ENNReal.ofReal r ≤ b)) : a = b := by
  rcases lt_trichotomy a b with g|g|g
  · obtain ⟨r,_,l,u⟩ := ENNReal.lt_iff_exists_real_btwn.mp g
    exact (l.not_ge ((h r (ENNReal.ofReal_pos.mp (bot_le.trans_lt l))).mpr u.le)).elim
  · exact g
  · obtain ⟨r,_,l,u⟩ := ENNReal.lt_iff_exists_real_btwn.mp g
    exact (l.not_ge ((h r (ENNReal.ofReal_pos.mp (bot_le.trans_lt l))).mp u.le)).elim

theorem extreme_tests : Tests (system p u) (boundary p u) := by
  constructor
  · intro f hf
    refine ⟨?_,hf.1.2.2.1,read_many hf.1⟩
    change f 0 = 0
    simpa using read_many hf.1 0 0
  · intro f hf
    exact zero_lt_one.trans_eq hf.1.1.symm
  intro x y
  apply threshold_eq
  intro r hr
  have supply : ∃ n : ℕ, p.moves u (n • (x + p.unit u)) (p.unit u) :=
    ⟨1,by rw [one_smul]; exact (system p u).erase x⟩
  change ENNReal.ofReal r ≤ rate (system p u) (x+p.unit u) y ↔ _
  rw [boundary_test p u _ _ hr supply]
  simp only [le_iInf_iff]
  constructor
  · intro h f hf hy
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hy).mpr (h f hf))
  intro h f hf
  by_cases hy : 0 < f y
  · exact (le_div_iff₀ hy).mp ((ENNReal.ofReal_le_ofReal_iff
      (div_nonneg (hf.1.2.1 _) hy.le)).mp (h f hf hy))
  exact (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hy)).trans (hf.1.2.1 _)

theorem extreme_representation {D : p.domain u → ℝ} (d : Divergence (system p u) D) :
    D = 0 ∨ (0 < D (p.unit u) ∧ Represented (system p u) (boundary p u) D) :=
  (extreme_tests p u).represent d

end QuantumDivergenceIdentification
