import QuantumCommon.GapConstants
import QuantumCommon.GapResolve
import QuantumCommon.GapScale
import QuantumCommon.GapDecay

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ}
    {w z : E → ℝ} {v : E → E → ℂ} {i j : E} {δ e L : ℝ}

theorem gap_force
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hv : ∀ i, ∑ t, ‖v i t‖ ^ 2 = 1)
    (hd : 0 < δ) (hi : δ ≤ w i) (hj : δ ≤ w j)
    (hz : z i ≠ z j) (ho : star (v i) ⬝ᵥ v j ≠ 0)
    (he : 0 < e) (hL : 0 ≤ L)
    (h : trial k (@gapWord E n v) (@gapWordWeight E n w) (@gapWordSlope E n z) e L) (he' : e ≤ 1) :
    let c := δ * ‖star (v i) ⬝ᵥ v j‖ ^ 2 / 4
    let d := |z i - z j|
    (n : ℝ) * (c * (e*d/(2*gapScale k d))^2) <
      (4*(k:ℝ)+12)*(L+2) := by
  obtain ⟨J,f,D,C,hD,hS,hC,hB⟩ := h
  let m := ⌈L+1⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by linarith)
  have hl : L ≤ (m:ℝ) := le_trans (by linarith : L ≤ L+1) (Nat.le_ceil _)
  have hm' : (m:ℝ) ≤ L+2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ L+1 by linarith)
    dsimp only [m]
    linarith
  let d := |z i-z j|
  let c := δ * ‖star (v i) ⬝ᵥ v j‖ ^ 2 / 4
  let H := 8*((k:ℝ)+2)*(m:ℝ)/e
  let u := e / ((m:ℝ)*gapScale k d)
  let b := (n:ℝ) * (c * (e*d/(2*gapScale k d))^2)
  have hd' : 0 ≤ d := abs_nonneg _
  have hS' := gap_scale_pos k hd'
  have hH : 0 ≤ H := by unfold H; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hw' := gap_scale_window (k := k) hm he hd'
  obtain ⟨hp,hp'⟩ := read_word_mass hD hS hw ht hv
  have hm0 : (2:ℝ)^((2*k+4)*m) * (∑ r, ∑ q ∈ missed H (gapWordSlope z) (fun _ => C r),
      readWord w v D r q) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (hB H) (by positivity : 0 ≤ (2:ℝ)^((2*k+4)*m))).trans
      (gap_const_tail (k := k) hm he hl)
  have Hf : ∀ r : ℕ, m ≤ r → r ≤ 2*m*k →
      ∑ j, ‖probeChar (readWord w v D) (gapWordSlope z) ((r:ℝ) * u) j‖ ≤ exp (-b) := by
    intro r hr hr'
    have hne : i ≠ j := fun h => hz (congrArg z h)
    refine (gap_decay hD hS hw ht hv hne hd.le hi hj z _).trans (exp_le_exp.mpr ?_)
    rw [neg_mul]
    apply neg_le_neg
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (gap_scale_chord hm he he' hr hr') 2) hc)
      (Nat.cast_nonneg _)
  have hg := gap_resolve C hC hp hp' hH hu hw' hm hm0 Hf
  change b < _
  by_contra! hn
  exact (gap_const_band hm
    ((mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 4*(k:ℝ)+12)).trans hn)).not_ge hg

end QuantumCommon
