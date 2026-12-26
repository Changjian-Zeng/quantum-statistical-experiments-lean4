import QuantumCommon.WinMomentFace
import QuantumCommon.WinPolyGrid

/-! A concrete grid denominator for each block, uniform over all support frames. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1200000

def winPolyLength (L r : ℝ) : ℕ :=
  max 2 (max ⌈2*L+log r⌉₊ ⌈(2*L+log r)^2 * exp 1 / log r⌉₊)

theorem winSize_length {L r : ℝ} (hl : 0 ≤ L) (hr : 1 < r) :
    WinSize L r (winPolyLength L r) := by
  unfold winPolyLength
  refine ⟨hl, le_max_left _ _, ?_, ?_⟩
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_left _ _).trans (le_max_right _ _)))
  · apply (div_le_iff₀ (log_pos hr)).mp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_right _ _).trans (le_max_right _ _)))

theorem winSize_exists {L r : ℝ} (hl : 0 ≤ L) (hr : 1 < r) :
    ∃ N : ℕ, WinSize L r N ∧ (winNetNat N).card ≤ 2*(winPolyLength L r - 1) :=
  ⟨_,winSize_length hl hr,winNetNat_card _⟩

theorem winPoly_log {x c : ℝ} {N t : ℕ} (hx : 0 < x) (hu : x ≤ 1)
    (h : x⁻¹ ≤ (2:ℝ)^N) (hc : 1 ≤ c) (ht : c ≤ 2^t) :
    |log x⁻¹| ≤ ((N+t:ℕ):ℝ)*log 2 ∧ |log (c⁻¹*x⁻¹)| ≤ ((N+t:ℕ):ℝ)*log 2 := by
  have hc' := zero_lt_one.trans_le hc
  have h₁ := log_le_log (inv_pos.mpr hx) h
  have h₂ := log_le_log hc' ht
  rw [log_pow] at h₁ h₂
  have hp := log_nonneg ((one_le_inv₀ hx).mpr hu)
  have hq := log_nonneg hc
  rw [log_mul (inv_ne_zero hc'.ne') (inv_ne_zero hx.ne'), log_inv c, Nat.cast_add]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem winPoly_width (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    ∃ L M : ℕ, ∀ (n m : ℕ) (u : WinFace (fun i => tensorPowerMat (X i) n))
      (v : WinFace (fun i => tensorPowerMat (Y i) m)) (c : ℝ) (t : ℕ),
      1 ≤ c → c ≤ 2^t →
      let B := ((max (L*n) (M*m) + t : ℕ):ℝ) * log 2
      (∀ i, |log ((u.weakPos.1.eigenvalues i)⁻¹)| ≤ B) ∧
      (∀ j, |log (c⁻¹ * (v.weakPos.1.eigenvalues j)⁻¹)| ≤ B) := by
  obtain ⟨L,M,hLM⟩ := winMoment_faces (X := X) (Y := Y) (hx 0).1 (hy 0).1
  refine ⟨L,M,?_⟩
  intro n m u v c t hc ht B
  obtain ⟨h₁,h₂⟩ := hLM n m u v
  have hu := (winFace_full u (fun i => tensorPowerMat_isQuantumState (hx i) n)).1
  have hv := (winFace_full v (fun i => tensorPowerMat_isQuantumState (hy i) m)).1
  exact ⟨fun i => (winPoly_log (u.weakPos.eigenvalues_pos i)
      (binPadding_eigen_upper u.weakPos hu.2 i) (h₁ i) hc ht).1,
    fun j => (winPoly_log (v.weakPos.eigenvalues_pos j)
      (binPadding_eigen_upper v.weakPos hv.2 j) (h₂ j) hc ht).2⟩

end QuantumCommon
