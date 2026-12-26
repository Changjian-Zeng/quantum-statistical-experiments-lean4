import PinRevSpanGain
import PinOrdLimitScale

noncomputable section
namespace PinRev
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed RegularBridge AnchorLift
open PinOrd CongruentForms Real Filter Topology
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker
set_option maxHeartbeats 1900000
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {B : Sq D}
  {t δ ε H β s c : ℝ}

theorem envelope_limit (m k : ℕ) (hs : 0 < s) (ht : 0 < t) (hb : β ≤ t^2/4) :
    ∀ᶠ n : ℕ in atTop,
      (m:ℝ) * (((n+1)^k : ℕ):ℝ) * (exp (2*s*(log 2+(β-t^2)*n)) * exp (2*s*β*n) +
      exp (2*s*β*n) * exp (2*s*(log 2+(β-t^2)*n))) ≤ exp (-(s*t^2/2)*n) := by
  have cp : 0 < s*t^2/2 := by positivity
  filter_upwards [poly_scale k (2*m*exp (2*s*log 2)) cp] with n hn
  have e : 2*s*(log 2+(β-t^2)*n) + 2*s*β*n = 2*s*log 2 + 2*s*(2*β-t^2)*n := by ring
  rw [mul_comm (exp (2*s*β*n)),← two_mul,← Real.exp_add,e,Real.exp_add,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  calc
    _ = 2*m*exp (2*s*log 2)*((n:ℝ)+1)^k * exp (2*s*(2*β-t^2)*n) := by ring
    _ ≤ exp (s*t^2/2*n) * exp (2*s*(2*β-t^2)*n) :=
      mul_le_mul_of_nonneg_right hn (exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,exp_le_exp,← add_mul]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
      linarith only [mul_le_mul_of_nonneg_left hb hs.le]

theorem window_claim (hB : IsQuantumState B) (pB : B.PosDef) (H : ℝ)
    {s δ : ℝ} (hs : 0 < s) (hu : s < 1/4) (hd : 0 < δ) : WindowClaim B H s δ := by
  let t := min 1 (δ/2)
  have ht : 0 < t := by unfold t; positivity
  have tl : t ≤ 1 := min_le_left _ _
  have td : 2*t ≤ δ := by linarith [show t ≤ δ/2 from min_le_right _ _]
  refine ⟨s*t^2/2,by positivity,?_⟩
  have mem : Set.Iio (t^2/4) ∈ 𝓝[>] (0:ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [mem] with β hb
  have b : β < t^2/4 := hb
  filter_upwards [envelope_limit (Fintype.card D) (2 * Fintype.card D ^ 2) hs ht b.le]
    with n e Q h
  obtain ⟨V,p,v⟩ := centered_window n B (δ*n) (by positivity)
  refine ⟨V,p,?_⟩
  intro x y hx hy
  have q := v _ _ _ (gain_tail hB pB h hs hu ht tl td hx) (gain_tail hB pB h hs hu ht tl td hy)
  exact q.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (gain_norm hB pB h hs hu hy) (exp_pos _).le)
    (mul_le_mul_of_nonneg_right (gain_norm hB pB h hs hu hx) (exp_pos _).le))
    (by positivity)).trans e)

end PinRev
#print axioms PinRev.envelope_limit
#print axioms PinRev.window_claim