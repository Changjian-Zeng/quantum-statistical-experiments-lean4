import QuantumSpectral.UniformCover
import QuantumSpectral.UniformRepeat
import QuantumSpectral.UniformSubspace
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

/-- The two lists and the single pair may depend on n, never on j. -/
theorem cover_amplification {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
    (d r : ℝ) (n : ℕ) (f : I → ↥S) (g : J → ↥R)
    (cf : ∀ i j, (f i).val * (f j).val = (f j).val * (f i).val)
    (cg : ∀ i j, (g i).val * (g j).val = (g j).val * (g i).val)
    (hf : ∀ X ∈ S, matTensorPow X n ≤ ∑ i, matTensorPow (f i).val n)
    (hg : ∀ Y ∈ R, matTensorPow Y n ≤ ∑ j, matTensorPow (g j).val n) :
    ∃ (x : S) (y : R), ∀ j : ℕ, 0 < j →
      (blockLoss S R d r n / (2 * Fintype.card I * Fintype.card J))^j ≤
        blockLoss {x.val} {y.val} d r (j*n) := by
  obtain ⟨i,k,E,F,ep,fp,le⟩ := cover_harmonic ns nr hs hr d r n f g cf cg hf hg
  have ln : 0 ≤ blockLoss S R d r n := by
    have pu : IsPositiveFamily (blockRows S d n) := by
      rw [← left_root_psd S hs]; exact positive_left _ _
    have pv : IsPositiveFamily (blockRows R r n) := by
      rw [← right_root_psd R hr]; exact positive_right _ _
    apply Real.sInf_nonneg
    rintro _ ⟨T,ht,u⟩
    obtain ⟨A,hA⟩ := ns.image (fun X => (scale d n : ℂ) • matTensorPow X n)
    obtain ⟨B,hB⟩ := nr.image (fun Y => (scale r n : ℂ) • matTensorPow Y n)
    exact (risk_nonnegative (pu A hA) (pv B hB) ht).trans (u A hA B hB)
  have cp : 0 < (2:ℝ) * Fintype.card I * Fintype.card J := by positivity
  rw [mul_comm] at le
  refine ⟨f i,g k,fun j hj => ?_⟩
  exact (pow_le_pow_left₀ (div_nonneg ln cp.le) ((div_le_iff₀ cp).mpr le) j).trans
    (pair_harmonic_repeat (hs _ (f i).property) (hr _ (g k).property) d r n E F ep fp j hj)

/-- A bound on all multiples transfers with no extra factor. -/
theorem amplify_to_limit {f : ℕ → ℝ} {a u : ℝ} {n : ℕ} (hn : 0 < n)
    (nn : ∀ k, 0 ≤ f k) (hu : 0 ≤ u)
    (lim : Tendsto (fun k : ℕ => (f k)^(1/(k:ℝ))) atTop (𝓝 u))
    (rep : ∀ j : ℕ, 0 < j → a^j ≤ f (j*n)) : a ≤ u^n := by
  by_contra! h
  have ha := (pow_nonneg hu n).trans_lt h
  have hv : u < a^(1/(n:ℝ)) := by
    rw [one_div]
    exact (pow_lt_pow_iff_left₀ hu (Real.rpow_nonneg ha.le _) hn.ne').mp
      (by rwa [Real.rpow_inv_natCast_pow ha.le hn.ne'])
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lim.eventually_lt_const hv)
  have hk' := hk ((k+1)*n) (by nlinarith)
  rw [one_div,one_div] at hk'
  have e := pow_lt_pow_left₀ hk' (Real.rpow_nonneg (nn _) _) (by positivity : (k+1)*n ≠ 0)
  rw [Real.rpow_inv_natCast_pow (nn _) (by positivity),Nat.mul_comm (k+1),pow_mul,
    Real.rpow_inv_natCast_pow ha.le hn.ne'] at e
  rw [Nat.mul_comm] at e
  exact (rep (k+1) (by omega)).not_gt e

end QuantumSpectral

#print axioms QuantumSpectral.cover_amplification
#print axioms QuantumSpectral.amplify_to_limit
