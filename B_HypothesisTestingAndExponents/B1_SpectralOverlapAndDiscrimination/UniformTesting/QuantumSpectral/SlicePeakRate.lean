import QuantumSpectral.SlicePeak
import QuantumSpectral.SliceFrequentPSD
import QuantumSpectral.SliceLowerRoot
import QuantumSpectral.SliceFinitePSD

/-! Exact operational rates and endpoint certificates at a shared maximal trace ray. -/
namespace QuantumSpectral
open Matrix Filter Set
open scoped MatrixOrder ComplexOrder Topology
variable {m : ℕ} {S R : Set (Space m)} {Z : Space m} {a b : ℝ}

theorem peak_root_limit (hz : Z.PosSemidef) (tr : Z.trace = 1)
    (p : TracePeak S Z a) (q : TracePeak R Z b) (d r : ℝ) :
    Tendsto (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop
      (𝓝 ((pathRadius S R d r)^2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [peak_power_loss hz tr p q,pow_mul,one_div,Real.pow_rpow_inv_natCast (sq_nonneg _) hn.ne']

theorem peak_quadratic (ks : IsCompact S) (kr : IsCompact R)
    (hz : Z.PosSemidef) (tr : Z.trace = 1)
    (p : TracePeak S Z a) (q : TracePeak R Z b) (d r : ℝ) :
    QuadraticSlices (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R))
      (pathRadius S R d r) := by
  have hc : 0 < pathRadius S R d r := by
    rw [peak_radius hz tr p q]
    exact lt_min (Real.exp_pos _) (Real.exp_pos _)
  apply (quadratic_iff_loss_psd ks kr ⟨_,p.member⟩ ⟨_,q.member⟩ p.positive q.positive d r hc).1.mp
  refine ⟨1,one_pos,0,fun n _ => ?_⟩
  simp [peak_power_loss hz tr p q]

variable {I J : Type} [Nonempty I] [Nonempty J]
  {X : I → Space m} {Y : J → Space m}
  (kx : IsCompact (range X)) (ky : IsCompact (range Y))
  (hz : Z.PosSemidef) (tr : Z.trace = 1)
  (p : TracePeak (range X) Z a) (q : TracePeak (range Y) Z b)
include kx ky hz tr p q

theorem peak_strict_cut (o : Bool) (d r : ℝ) :
    (d:EReal) < compactRate X Y o r ↔ d+a < 0 ∨ r+b < 0 := by
  have hx : ∀ i, (X i).PosSemidef := forall_mem_range.mp p.positive
  have hy : ∀ j, (Y j).PosSemidef := forall_mem_range.mp q.positive
  have lim := peak_root_limit hz tr p q d r
  have hp : 0 < pathRadius (range X) (range Y) d r := by
    rw [peak_radius hz tr p q]
    exact lt_min (Real.exp_pos _) (Real.exp_pos _)
  have cut : pathRadius (range X) (range Y) d r ^ 2 < (1:ℝ)^2 ↔
      d+a < 0 ∨ r+b < 0 := by
    rw [sq_lt_sq₀ hp.le zero_le_one,peak_radius hz tr p q,min_lt_iff,
      Real.exp_lt_one_iff,Real.exp_lt_one_iff]
    exact or_congr (by constructor <;> intro h <;> linarith)
      (by constructor <;> intro h <;> linarith)
  cases o
  · rw [direct_loss_psd kx ky hx hy,
      ← limsup_iff_lossBound_psd kx ky (range_nonempty X) (range_nonempty Y)
        p.positive q.positive d r one_pos,lim.limsup_eq,cut]
  · rw [frequent_loss_psd kx ky hx hy,
      ← liminf_iff_frequent_psd kx ky (range_nonempty X) (range_nonempty Y)
        p.positive q.positive d r one_pos,lim.liminf_eq,cut]

theorem peak_operational_rate (o : Bool) (r : ℝ) :
    compactRate X Y o r = if r+b < 0 then ⊤ else ((-a:ℝ):EReal) := by
  refine cuts_equal fun d => ?_
  rw [peak_strict_cut kx ky hz tr p q o d r]
  by_cases hr : r+b < 0
  · simp [hr]
  · rw [ite_eq_right hr,EReal.coe_lt_coe_iff,or_iff_left hr]
    constructor <;> intro h <;> linarith

end QuantumSpectral

#print axioms QuantumSpectral.peak_root_limit
#print axioms QuantumSpectral.peak_quadratic
#print axioms QuantumSpectral.peak_strict_cut
#print axioms QuantumSpectral.peak_operational_rate

