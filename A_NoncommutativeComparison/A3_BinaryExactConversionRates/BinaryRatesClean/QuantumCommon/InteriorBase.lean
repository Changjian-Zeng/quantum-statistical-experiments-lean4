import QuantumCommon.MaskSpread
import QuantumCommon.RootAttained
import QuantumCommon.CrossSpectrum
import QuantumCommon.SingularPairSpread

namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
  {p d : I → ℝ} {s : ℝ}

omit [DecidableEq I] in
theorem spread_constant (w b : I → ℝ) (hsum : ∑ i, w i = 1)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 < w i → b i = 0) (s : ℝ) (n : ℕ) :
    spreadMean w b s n 0 = 1 := by
  induction n with
  | zero => simp [spread_zero]
  | succ n ih =>
    rw [spread_succ,← hsum]
    apply Finset.sum_congr rfl
    intro i _
    rcases (hw i).eq_or_lt with h|h
    · rw [← h,zero_mul]
    · rw [hd i h,zero_add,ih,mul_one]

theorem profile_mass_bound (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    maximalMass A B n ≤ commonProfile A B s ^ n := by
  have h₁ := tpow_psd ha n
  have h₂ := tpow_psd hb n
  have hu := trace_le_root h₁ h₂ (common_trace_max h₁ h₂).1
  rw [root_tpow ha hb] at hu
  exact hu.trans (pow_le_pow_left₀ (psd_root_nn ha hb)
    ((profile_min ha hb).2 ⟨s,hs,rfl⟩) n)

theorem interior_comparison (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (he : 0 < commonProfile A B s)
    (rule : ∀ (w b : I → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      ∀ c : ℝ, 0 < c → (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c ≤ spreadMean w b s n 0) →
      ∀ i, 0 < w i → b i = 0)
    {c : ℝ} (hc : 0 < c)
    (hl : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c * commonProfile A B s ^ n ≤ maximalMass A B n) :
    (∀ r ∈ Set.Icc (0:ℝ) 1, commonProfile A B r = commonProfile A B s) ∧
    (∀ n, maximalMass A B n = commonProfile A B s ^ n) := by
  obtain ⟨V,a,b,hv,h₁,h₂,ea,eb⟩ := exists_psd_pair ha hb
  let p := sharedWeight (colMass V) a b
  let d := sharedRatio a b
  have hp : ∀ i, 0 ≤ p i := sharedWeight_nonneg (fun i => (colMass_pos hv i).le) a b
  have hd : ∀ i, 0 < d i := sharedRatio_pos a b
  have ht : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have e : commonProfile A B s = pressure p d s := profile_eq hv h₁ h₂ ea eb ht
  rw [e] at he hl
  let w (i : I) := p i * exp (s * log (d i)) / pressure p d s
  let u (i : I) := log (d i)
  have hw (i : I) : 0 ≤ w i := div_nonneg (mul_nonneg (hp i) (exp_pos _).le) he.le
  have hw' : ∑ i, w i = 1 := by
    unfold w
    rw [← Finset.sum_div]
    exact div_self he.ne'
  have hz (n : ℕ) : overlap p d n = pressure p d s ^ n * spreadMean w u s n 0 :=
    spread_identity hd he n
  have hzero : ∀ i, 0 < w i → u i = 0 := by
    apply rule w u hw hw' (c/2) (half_pos hc)
    intro N
    obtain ⟨n,hn,hc'⟩ := hl N
    have hu := hc'.trans (pair_sandwich hv h₁ h₂ ea eb n).2
    rw [hz] at hu
    refine ⟨n,hn,?_⟩
    apply le_of_mul_le_mul_right _ (pow_pos he n)
    linarith only [hu]
  constructor
  · intro r hr
    rw [profile_eq hv h₁ h₂ ea eb hr,e]
    apply Finset.sum_congr rfl
    intro i _
    change p i * exp (r * u i) = p i * exp (s * u i)
    rcases (hp i).eq_or_lt with hi|hi
    · rw [← hi,zero_mul,zero_mul]
    · rw [hzero i (div_pos (mul_pos hi (exp_pos _)) he), mul_zero,mul_zero]
  intro n
  refine le_antisymm (profile_mass_bound ha hb ht n) ?_
  have h := (pair_sandwich hv h₁ h₂ ea eb n).1
  rw [hz,spread_constant w u hw' hw hzero,mul_one] at h
  rwa [e]

theorem edge_match {x y t : ℝ} {n m : ℕ} (hx : 0 < x) (hy : 0 < y)
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (he : (n:ℝ)*log (x/y) = m*t)
    (ht : edgeSeg x y s ^ n = commonProfile A B s ^ m) :
    x^n = commonProfile A (tiltRow B t) s ^ m := by
  obtain ⟨V,a,b,hv,h₁,h₂,ea,eb⟩ := exists_psd_pair ha hb
  have et := profile_eq hv h₁ h₂ ea eb hs
  have e' : commonProfile A (tiltRow B t) s = exp (s*t) * commonProfile A B s := by
    rw [et,← scaled_pressure]
    exact profile_eq hv h₁ (fun i => mul_nonneg (exp_pos _).le (h₂ i)) ea (scaled_diag eb t) hs
  rw [e',mul_pow,← ht,edgeSeg,ite_eq_left (And.intro hx hy),mul_pow,
    ← exp_nat_mul,← exp_nat_mul,mul_left_comm,← exp_add]
  rw [log_div hy.ne' hx.ne']
  rw [log_div hx.ne' hy.ne'] at he
  rw [show (m:ℝ)*(s*t) + n*(s*(log y-log x)) = 0 by
    linear_combination -s * he, exp_zero,mul_one]

end QuantumCommon
