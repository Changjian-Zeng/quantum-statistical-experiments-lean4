import QuantumSpectral.SliceBridge
import QuantumSpectral.SlicePositive
import QuantumSpectral.FaithfulTesting

/-! Two-sided polynomial control at the radius, and strict comparisons off it. -/
namespace QuantumSpectral
open Matrix Filter
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {S R : Set (Space m)}
  (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
  (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ)

include ks kr ns nr hs hr in
theorem path_polynomial_lower :
    ∃ K : ℝ, 0 < K ∧ ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      (pathRadius S R d r)^(2*n) ≤ K*((n:ℝ)+1)^k*blockLoss S R d r n := by
  obtain ⟨C,δ,hc,hd,_,_,lower⟩ := path_lower ks kr ns nr hs hr d r
  obtain ⟨b,hb,D,up⟩ := mesh_polynomial hc hd m
  exact ⟨b,hb,D,fun n hn => (lower n hn).trans
    (mul_le_mul_of_nonneg_right (up n) (word_loss_positive ks kr ns nr hs hr d r n))⟩

private theorem envelope_mono {a b : ℝ} {i j : ℕ} (ha : 0 < a)
    (ab : a ≤ b) (ij : i ≤ j) (n : ℕ) :
    a*((n:ℝ)+1)^i ≤ b*((n:ℝ)+1)^j := by
  have h : (1:ℝ) ≤ n+1 := le_add_of_nonneg_left (by positivity)
  exact mul_le_mul ab (pow_le_pow_right₀ h ij) (by positivity) (ha.le.trans ab)

include ks kr ns nr hs hr

theorem lossBound_iff_sandwich :
    LossBound S R d r (pathRadius S R d r) ↔
      ∃ K : ℝ, 0 < K ∧ ∃ k : ℕ, ∀ n : ℕ, 0 < n →
        (pathRadius S R d r)^(2*n) ≤ K*((n:ℝ)+1)^k*blockLoss S R d r n ∧
        blockLoss S R d r n ≤ K*((n:ℝ)+1)^k*(pathRadius S R d r)^(2*n) := by
  constructor
  · rintro ⟨C,hC,i,u⟩
    obtain ⟨D,hD,j,l⟩ := path_polynomial_lower ks kr ns nr hs hr d r
    refine ⟨max C D,lt_max_of_lt_left hC,max i j,fun n hn => ⟨?_,?_⟩⟩
    · exact (l n hn).trans (mul_le_mul_of_nonneg_right
        (envelope_mono hD (le_max_right _ _) (le_max_right _ _) n)
        (word_loss_positive ks kr ns nr hs hr d r n))
    · have p : 0 ≤ pathRadius S R d r ^ (2*n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      exact (u n hn).trans (mul_le_mul_of_nonneg_right
        (envelope_mono hC (le_max_left _ _) (le_max_left _ _) n)
        p)
  · rintro ⟨K,hK,k,h⟩
    exact ⟨K,hK,k,fun n hn => (h n hn).2⟩

theorem lossBound_above {c : ℝ} (gt : pathRadius S R d r < c) :
    LossBound S R d r c := by
  obtain ⟨B,hB,h⟩ := path_decompose (Interpolation.slice_all m) ks kr ns nr hs hr gt
  refine ⟨4*B^2,by positivity,2*m^2,fun n _ => ?_⟩
  simpa only [zero_mul,add_zero] using
    split_to_loss (d:=d) (r:=r) (K:=B) (c:=c) ns nr hs hr 0 n (by simpa using h n)

theorem not_lossBound_below {c : ℝ} (hc : 0 < c) (lt : c < pathRadius S R d r) :
    ¬ LossBound S R d r c := by
  rintro ⟨C,hC,i,u⟩
  obtain ⟨D,hD,j,l⟩ := path_polynomial_lower ks kr ns nr hs hr d r
  obtain ⟨q,hq,hp'⟩ := exists_between (pow_lt_pow_left₀ lt hc.le (by decide : 2 ≠ 0))
  obtain ⟨n,hn,small⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (eventual_power_le (by positivity) hq (j+i) (D*C))).exists
  have le := (l n hn).trans (mul_le_mul_of_nonneg_left (u n hn) (by positivity))
  rw [pow_mul,pow_mul] at le
  exact (pow_lt_pow_left₀ hp' ((sq_nonneg _).trans hq.le) hn.ne').not_ge
    (le.trans (le_trans (by rw [pow_add]; exact le_of_eq (by ring)) small))

end QuantumSpectral

#print axioms QuantumSpectral.path_polynomial_lower
#print axioms QuantumSpectral.lossBound_iff_sandwich
#print axioms QuantumSpectral.lossBound_above
#print axioms QuantumSpectral.not_lossBound_below

