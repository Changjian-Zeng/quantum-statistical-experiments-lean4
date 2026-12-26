import QuantumCommon.GapHigh
import QuantumCommon.GapFar
import QuantumCommon.GapAverage

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {q M N p U : ℕ} {μ τ : ℝ}
    {w : J → I → ℝ} {x : I → ℝ}

theorem gap_alias_tail {D : ℕ}
    (h : ∀ l : ℤ, (M:ℤ) ≤ |l| → |l| ≤ (D:ℤ) →
      ∑ j, ‖probeChar w x (-(l:ℝ)*τ) j‖ ≤ exp (-(16 * |(l:ℝ)|))) :
    ∑ j, aliasTail D M τ w x j ≤ 4 * exp (-(16*(M:ℝ))) := by
  let S := (gapModes D).filter (fun l => (M:ℤ) ≤ |l|)
  let T := S.image (fun l => 16*l)
  have hs (r) (hr : r ∈ T) : 16*(M:ℝ) ≤ |(0:ℝ)-(r:ℝ)| := by
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hr
    have h' : (M:ℝ) ≤ |(l:ℝ)| := by exact_mod_cast (Finset.mem_filter.mp hl).2
    push_cast
    rw [zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16)]
    linarith
  have hg := gap_sum_le T 0 (16*(M:ℝ)) hs
  unfold T at hg
  rw [Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)] at hg
  unfold aliasTail
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum ?_) hg
  intro l hl
  obtain ⟨hc,hm⟩ := Finset.mem_filter.mp hl
  have ht := h l hm (abs_le.mpr (Finset.mem_Icc.mp hc))
  push_cast
  rw [zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16)]
  exact ht

theorem gap_sample {R : ℕ} {H : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hk : 16*k ≤ R) (hN : N = 32*R) (hp : 0 < p)
    (hU : 2*(p*N) < U) (ht : 0 ≤ τ) (hH : τ * H ≤ 1/(4*(R:ℝ)))
    (C : J → Finset ℝ) (hc : ∀ j, (C j).card ≤ k)
    (hw : ∀ j i, 0 ≤ w j i) (h1 : ∑ j, ∑ i, w j i = 1)
    (hg : ∀ l : ℤ, (M:ℤ) ≤ |l| → |l| ≤ ((p*N:ℕ):ℤ) →
      ∑ j, ‖probeChar w x (-(l:ℝ)*τ) j‖ ≤ exp (-(16 * |(l:ℝ)|))) :
    1/2 ≤ (2:ℝ)^(6*M+1) * (4 * exp (-(16*(M:ℝ))) +
      ((∑ j, ∑ i ∈ missed H x (fun _ => C j), w j i) +
        (U:ℝ)/N * (1/4:ℝ)^(2*(p-1)))) := by
  let q := 4*M
  have hn : 0 < N := by omega
  have hu : 0 < U := by omega
  have hR' : 2*R < U := by have := Nat.le_mul_of_pos_left N hp; omega
  have hμ : 0 < gapMean N p U := pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (gap_mean_floor hn hp hU)) (by positivity)
  obtain ⟨c,h0,ha,hs⟩ := gap_series hn hp hU
  have hh := fun j (b : Fin U) =>
    field_bands (q := q) (p := p) (N := N) rfl hM hμ.le h0 ha hs w x τ j b
  have hh' := gap_sparse_total (gapField N p q U w x τ) (gapBad q U R τ C)
    (fun j => ∑ i, w j i) (aliasTail (p*N) M τ w x) (gapError N p U H x C w)
    hM rfl hu hμ (fun j => Finset.sum_nonneg fun i _ => hw j i) h1
    (fun j => by unfold aliasTail; positivity) (gap_field_nonneg hw x τ)
    (gap_bad_count hR hk hR' τ C hc) (gap_field_far hR hN hp hU ht hH hw x C)
    (fun j b => (hh j b).1) (fun j b => (hh j b).2)
  rw [gap_error_sum N p U H x C h1] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_left (add_le_add_left (gap_alias_tail hg) _) (by positivity))

end QuantumCommon
