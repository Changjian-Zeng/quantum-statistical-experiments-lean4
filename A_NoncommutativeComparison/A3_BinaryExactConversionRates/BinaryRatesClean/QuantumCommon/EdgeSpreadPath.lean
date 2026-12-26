import QuantumCommon.EdgeSpreadGrid
import QuantumCommon.EdgeSpreadPeak

/-! A positive lower bound along an unbounded subsequence forces all
positive-weight translations to agree. Otherwise an almost maximum
forces too many large values on a separated progression. -/
namespace QuantumCommon
open Finset
variable {ι : Type} [Fintype ι] {w d : ι → ℝ} {f : ℕ → ℝ → ℝ}

theorem spread_path (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (he : ∀ n t, f (n+1) t = ∑ i, w i * f n (t+d i))
    {n : ℕ} {M a : ℝ} (hu : ∀ t, f n t ≤ M)
    {i j : ι} (ha : 0 ≤ a) (hi : a ≤ w i) (hj : a ≤ w j)
    {k r : ℕ} (hk : k ≤ r) (t : ℝ) :
    a^r * (M - f n (t + r*d j + k*(d i - d j))) ≤ M - f (n+r) t := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 := spread_drop hw hs he hu i ha hi k (t+l*d j)
  have h2 := spread_drop hw hs he (spread_bound hw hs he hu k) j ha hj l t
  rw [pow_add,mul_comm (a^k),mul_assoc,Nat.cast_add,
    show t + ((k:ℝ)+l)*d j + k*(d i - d j) = t + l*d j + k*d i by ring,← Nat.add_assoc]
  exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg ha l)).trans h2

theorem spread_le (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hb : ∀ t, f 0 t ≤ 1)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ t, R ≤ |t| → f 0 t ≤ ε)
    (he : ∀ n t, f (n+1) t = ∑ i, w i * f n (t+d i))
    {c : ℝ} (hc : 0 < c) (hl : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c ≤ f n 0)
    {i j : ι} (hi : 0 < w i) (hj : 0 < w j) : d i ≤ d j := by
  by_contra! hbad
  have hg : 0 < d i - d j := sub_pos.mpr hbad
  let a := min (w i) (w j)
  have ha : 0 < a := lt_min hi hj
  obtain ⟨R,hR⟩ := ht (c/4) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (2*R/(d i - d j)))
  obtain ⟨hN₁,hN₂⟩ := max_lt_iff.mp hN
  let D := N * (d i - d j)
  have hD : 0 < D := mul_pos hN₁ hg
  have hD' : 2*R < D := (div_lt_iff₀ hg).mp hN₂
  obtain ⟨K,hK⟩ := exists_nat_gt (4/c)
  have hK' := (div_lt_iff₀ hc).mp hK
  let r := K*N
  have hl' (n : ℕ) (M : ℝ) (hu : ∀ u, f n u ≤ M) : c ≤ M := by
    obtain ⟨m,hm,he'⟩ := hl n
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
    exact he'.trans (spread_bound hw hs he hu l 0)
  obtain ⟨n,M,t,hM,hu,hnear⟩ := spread_near f hb hl' r
    (show 0 < a^r * (c/2) by positivity)
  let u := t + r*d j
  have hbig (k : ℕ) (hk : k ∈ range K) : c/2 ≤ f n (u + k*D) := by
    have hk' : k*N ≤ r := Nat.mul_le_mul_right _ (mem_range.mp hk).le
    have hd := spread_path hw hs he hu ha.le (min_le_left _ _) (min_le_right _ _) hk' t
    have hw' := (mul_lt_mul_iff_right₀ (pow_pos ha r)).mp (hd.trans_lt hnear)
    rw [Nat.cast_mul k N,mul_assoc (k:ℝ)] at hw'
    change M - f n (u + k*D) < c/2 at hw'
    linarith only [hw',hM]
  have hall := (sum_le_sum hbig).trans (spread_grid w d f hw hs hb he
    (show 0 < c/4 by positivity) hR hD hD' K n u)
  rw [sum_const,card_range,nsmul_eq_mul] at hall
  linarith only [hall,hK']

end QuantumCommon
