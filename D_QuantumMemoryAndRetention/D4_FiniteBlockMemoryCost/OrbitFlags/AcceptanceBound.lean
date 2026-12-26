import SharedTest
import Tomography

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
variable {d n m e : ℕ} {A D q δ c : ℝ}
  {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}
  {Φ : CPTPMap ι ο} (S : Rotation Φ n m e B x₀ δ A D q)

structure Reconstruction where
  k : ℕ
  code : (Fin m → Fin k) ≃ Fin S.test.outcomes
  N : Fin k → Space d
  positive : ∀ i, 0 ≤ N i
  total : ∑ i, N i = 1
  F : (Fin k → ℝ) →L[ℝ] Space d
  recovers : ∀ ρ : Space d, ρ.IsHermitian → F (readout N ρ) = ρ
  estimate : ∀ w, S.test.estimate (code w) = F (histogram w)
  event : ∀ i (z : Sample e), dist (B z.1 z.2) (S.test.estimate i) ≤ S.test.radius → z ∈ S.test.event i
  state : ∀ᵐ z ∂S.law, IsQuantumState (B z.1 z.2)

variable {S} (R : Reconstruction S)

def Reconstruction.reference (z : Sample e) := repeatedLaw R.code R.N (B z.1 z.2)

def Reconstruction.entropy (z : Sample e) := discrepancy (S.outcome z) (R.reference z)

theorem Reconstruction.tail {r t : ℝ} (hm : 0 < m)
    (hr : 0 ≤ r) (small : decodeSize R.F * r ≤ S.test.radius)
    (scale : t + Real.log (2 * (R.k:ℝ)) ≤ m*r^2/2) :
    ∀ᵐ z ∂S.law, predMass (S.missed z) (R.reference z) ≤ Real.exp (-t) := by
  filter_upwards [R.state] with z hz
  apply repeated_tail R.code R.positive R.total R.recovers hz hm hr scale
  intro w bad close
  apply bad
  apply R.event
  rw [R.estimate]
  exact close.trans small

theorem Reconstruction.high {r t : ℝ} (hm : 0 < m)
    (hr : 0 ≤ r) (small : decodeSize R.F * r ≤ S.test.radius)
    (ht : 0 < t) (scale : t + Real.log (2 * (R.k:ℝ)) ≤ m*r^2/2)
    (meas : StronglyMeasurable S.U)
    (dom : ∀ᵐ z ∂S.law, ∀ i, 0 < S.outcome z i → 0 < R.reference z i)
    (finite : Integrable R.entropy S.law)
    (avg : (∫ z, R.entropy z ∂S.law) + 1 ≤ t/16) :
    15/16 ≤ ∫ z, S.approve z ∂S.law := by
  apply S.approve_high meas R.reference ht _ finite avg
  filter_upwards [R.state,dom,R.tail hm hr small scale] with z hz hdom tail
  obtain ⟨a,b⟩ := repeated_total R.code R.positive R.total hz
  exact ⟨a,b,hdom,tail⟩

theorem Reconstruction.accurate {r t : ℝ} (hm : 0 < m)
    (hr : 0 ≤ r) (small : decodeSize R.F * r ≤ S.test.radius)
    (ht : 0 < t) (scale : t + Real.log (2 * (R.k:ℝ)) ≤ m*r^2/2)
    (meas : StronglyMeasurable S.U)
    (dom : ∀ᵐ z ∂S.law, ∀ i, 0 < S.outcome z i → 0 < R.reference z i)
    (finite : Integrable R.entropy S.law)
    (avg : (∫ z, R.entropy z ∂S.law) + 1 ≤ t/16)
    (low : (∫ z, S.loss z ∂S.law) ≤ 1/16) : S.Accurate :=
  ⟨S.approve_integrable meas,S.loss_integrable meas,
    R.high hm hr small ht scale meas dom finite avg,low⟩

theorem Reconstruction.rank_bound {r t : ℝ} (hm : 0 < m)
    (hr : 0 ≤ r) (small : decodeSize R.F * r ≤ S.test.radius)
    (ht : 0 < t) (scale : t + Real.log (2 * (R.k:ℝ)) ≤ m*r^2/2)
    (meas : StronglyMeasurable S.U)
    (dom : ∀ᵐ z ∂S.law, ∀ i, 0 < S.outcome z i → 0 < R.reference z i)
    (finite : Integrable R.entropy S.law)
    (avg : (∫ z, R.entropy z ∂S.law) + 1 ≤ t/16)
    (low : (∫ z, S.loss z ∂S.law) ≤ 1/16)
    (sep : SeparatedOn B x₀ δ c) (hc : 0 < c) (hD : 0 ≤ D) (hq : 0 < q)
    {k : ℕ} (rank : ∀ j, (Φ.kraus j).rank ≤ k) :
    (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * k := by
  have ok := R.accurate hm hr small ht scale meas dom finite avg low
  exact ((S.recorded ok).toProjected sep hc hD hq).lower rank

theorem accuracy_parameters {g C L K ρ E : ℝ} (hg : 1 ≤ g) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (avg : E ≤ C * g)
    (scale : 2 * (16 * (C + 1) + |L|) * g * (K + 1)^2 ≤ m * ρ^2) :
    ∃ r t : ℝ, 0 ≤ r ∧ K*r ≤ ρ ∧ 0 < t ∧ t + L ≤ m*r^2/2 ∧ E + 1 ≤ t/16 := by
  have hg' : 0 < g := by linarith
  have hk' : 0 < K + 1 := by positivity
  refine ⟨ρ/(K+1),16*(C+1)*g,by positivity,?_,by positivity,?_,by linarith⟩
  · rw [← mul_div_assoc,div_le_iff₀ hk']
    nlinarith
  have h : L ≤ |L| * g := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hg)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 2),
    le_div_iff₀ (by positivity)]
  refine le_trans ?_ scale
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem Reconstruction.linear_entropy {C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    (meas : StronglyMeasurable S.U)
    (dom : ∀ᵐ z ∂S.law, ∀ i, 0 < S.outcome z i → 0 < R.reference z i)
    (finite : Integrable R.entropy S.law)
    (avg : (∫ z, R.entropy z ∂S.law) ≤ C * (((n-m:ℕ):ℝ)+1))
    (scale : 2 * (16 * (C + 1) + |Real.log (2 * (R.k:ℝ))|) *
      (((n-m:ℕ):ℝ)+1) * (decodeSize R.F + 1)^2 ≤ m * S.test.radius^2)
    (low : (∫ z, S.loss z ∂S.law) ≤ 1/16) : S.Accurate := by
  have hk : 0 ≤ decodeSize R.F := R.F.opNorm_nonneg
  obtain ⟨r,t,hr,small,ht,b,a⟩ := accuracy_parameters (by simp) hC hk S.test.nonneg avg scale
  exact R.accurate hm hr small ht b meas dom finite a low

end LieMemory
