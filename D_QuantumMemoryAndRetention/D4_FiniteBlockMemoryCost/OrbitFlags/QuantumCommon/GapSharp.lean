import QuantumCommon.GapSample
import QuantumCommon.GapGaussian
import QuantumCommon.GapReject
import QuantumCommon.GapThreshold
import QuantumCommon.GapCut

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ}
    {w z : E → ℝ} {v : E → E → ℂ} {i j : E} {δ e L : ℝ}

theorem gap_uncertainty {I J : Type} [Fintype I] [Fintype J]
    {p : J → I → ℝ} {x : I → ℝ} {u v c : ℝ}
    (C : J → Finset ℝ) (hc : ∀ j, (C j).card ≤ k) (hk : 0 < k)
    (hp : ∀ j i, 0 ≤ p j i) (hs : ∑ j, ∑ i, p j i = 1)
    (he : 0 < e) (he' : e ≤ 1) (hL : 0 ≤ L)
    (h : ∀ H : ℝ, (∑ j, ∑ i ∈ missed H x (fun _ => C j), p j i) ≤
      8 * exp 2 * exp (L - e*H))
    (hu : u ≠ v) (hpos : 0 < c)
    (hd : ∀ t : ℝ, ∑ j, ‖probeChar p x t j‖ ≤
      exp (-(n:ℝ) * (c * ‖gapPhase (t*u) - gapPhase (t*v)‖^2))) :
    (n:ℝ)*e^2 ≤ (64*512^2*16^2*(1+|u-v|)^2/(c*|u-v|^2)) * (k:ℝ)^2 * (L+1) := by
  let M := ⌊L⌋₊ + 1
  have hm : 0 < M := Nat.succ_pos _
  have hl : L ≤ (M:ℝ) := by
    simpa [M] using (Nat.lt_floor_add_one L).le
  have hm' : (M:ℝ) ≤ L+1 := by
    simpa [M] using Nat.floor_le hL
  have hΔ := abs_pos.mpr (sub_ne_zero.mpr hu)
  rw [show L+1 = (L-1)+2 by ring] at hm' ⊢
  refine gap_threshold_sq hpos hΔ he hm hm' ?_
  by_contra! hn
  let R := 16*k
  let N := 32*R
  let P := 8*M
  let U := 2*(P*N)+1
  let H := 16*(M:ℝ)/e
  let τ := 1 / ((N:ℝ)*(H*(1+|u-v|)))
  have hR : 0 < R := by unfold R; omega
  have hN : 0 < N := by unfold N; omega
  have hP : 0 < P := by unfold P; omega
  have hH : 0 < H := by unfold H; positivity
  have ht : 0 ≤ τ := by unfold τ; positivity
  have hg : τ * H ≤ 1/(4*(R:ℝ)) := by
    unfold τ
    have hNr : (N:ℝ) = 32 * R := by simp [N]
    rw [hNr]
    field_simp
    nlinarith
  have hf : ∀ l : ℤ, (M:ℤ) ≤ |l| → |l| ≤ ((P*N:ℕ):ℤ) →
      ∑ j, ‖probeChar p x (-(l:ℝ)*τ) j‖ ≤ exp (-(16*|(l:ℝ)|)) :=
    fun l h1 h2 => (hd _).trans (gap_gaussian hu hpos he he' hm hN rfl hn l h1 h2)
  have hm0 := gap_sample (N := N) (U := U) hm hR le_rfl rfl hP (Nat.lt_succ_self _) ht hg
    C hc hp hs hf
  have hx := h H
  rw [show e*H = 16*(M:ℝ) by unfold H; field_simp] at hx
  exact (gap_reject (U := U) (p := P) hm hN rfl rfl hl).not_ge
    (hm0.trans (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_left hx _) _)
      (by positivity)))

theorem gap_trial_sharp
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hv : ∀ i, ∑ t, ‖v i t‖ ^ 2 = 1)
    (hd : 0 < δ) (hi : δ ≤ w i) (hj : δ ≤ w j)
    (hz : z i ≠ z j) (ho : star (v i) ⬝ᵥ v j ≠ 0)
    (he : 0 < e) (hL : 0 ≤ L)
    (h : trial k (@gapWord E n v) (@gapWordWeight E n w) (@gapWordSlope E n z) e L) (he' : e ≤ 1) :
    let c := δ * ‖star (v i) ⬝ᵥ v j‖ ^ 2 / 4
    let d := |z i-z j|
    0 < k ∧ (n:ℝ)*e^2 ≤ (64*512^2*16^2*(1+d)^2/(c*d^2)) * (k:ℝ)^2 * (L+1) := by
  have hk := (gap_cut hw ht hv hd hi hj hz ho he hL h).1
  obtain ⟨J,f,D,C,hD,hS,hC,hB⟩ := h
  obtain ⟨hp,hp'⟩ := read_word_mass hD hS hw ht hv
  have hne : i ≠ j := fun h => hz (congrArg z h)
  have hnorm := norm_pos_iff.mpr ho
  exact ⟨hk, gap_uncertainty C hC hk hp hp' he he' hL hB hz
    (by positivity : 0 < δ * ‖star (v i) ⬝ᵥ v j‖ ^ 2 / 4)
    (gap_decay hD hS hw ht hv hne hd.le hi hj z)⟩

end QuantumCommon
