import QuantumCommon.WinSpec

/-! The best admissible labels at a fixed common scale. The fallback label
is never used at a spectral value with a valid label. -/

noncomputable section
namespace QuantumCommon
open Matrix Finset QCert
open scoped ComplexOrder

def winSpecLo (K : ℕ) (r x : ℝ) : ℕ :=
  let s := (range (K+1)).filter (fun k => 2^k * r ≤ x⁻¹)
  if h : s.Nonempty then s.max' h else 0

def winSpecHi (K : ℕ) (r x : ℝ) : ℕ :=
  let s := (range (K+1)).filter (fun k => x⁻¹ ≤ 2^k * r)
  if h : s.Nonempty then s.min' h else 0

variable {K k : ℕ} {r x : ℝ}

theorem winSpecLo_best (hk : k ≤ K) (h : 2^k * r ≤ x⁻¹) :
    winSpecLo K r x ≤ K ∧ 2^winSpecLo K r x * r ≤ x⁻¹ ∧ k ≤ winSpecLo K r x := by
  let s := (range (K+1)).filter (fun j => 2^j * r ≤ x⁻¹)
  have hm : k ∈ s := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk), h⟩
  have hn : s.Nonempty := ⟨k, hm⟩
  have he : winSpecLo K r x = s.max' hn := dite_eq_left hn
  rw [he]
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (s.max'_mem hn)
  exact ⟨Nat.le_of_lt_succ (mem_range.mp h₁),h₂,s.le_max' k hm⟩

theorem winSpecHi_best (hk : k ≤ K) (h : x⁻¹ ≤ 2^k * r) :
    winSpecHi K r x ≤ K ∧ x⁻¹ ≤ 2^winSpecHi K r x * r ∧ winSpecHi K r x ≤ k := by
  let s := (range (K+1)).filter (fun j => x⁻¹ ≤ 2^j * r)
  have hm : k ∈ s := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk), h⟩
  have hn : s.Nonempty := ⟨k, hm⟩
  have he : winSpecHi K r x = s.min' hn := dite_eq_left hn
  rw [he]
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (s.min'_mem hn)
  exact ⟨Nat.le_of_lt_succ (mem_range.mp h₁),h₂,s.min'_le k hm⟩

theorem winSpec_sum {z : ℝ} (hz : 0 ≤ z) {i j : ℕ} (h : i ≤ j) :
    binSum z i ≤ binSum z j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

variable {U V I : Type} [Fintype U] [Fintype V]
  {a : U → ℕ} {b : V → ℕ} {d : U → ℝ} {e : V → ℝ}

theorem winSpec_interval {J : Matrix U I ℂ} {L : Matrix V I ℂ}
    (ha : ∀ i, a i ≤ K) (hb : ∀ i, b i ≤ K)
    (hx : ∀ i, 2^a i * r ≤ (d i)⁻¹) (hy : ∀ i, (e i)⁻¹ ≤ 2^b i * r)
    (hi : BinInterval (binEffects J) (binEffects L) a b) :
    BinInterval (binEffects J) (binEffects L)
      (fun i => winSpecLo K r (d i)) (fun i => winSpecHi K r (e i)) := by
  intro z hz hz'
  have hp : 0 ≤ z := by linarith
  have h₁ := binEval_mono (binEffects_psd J)
    (fun i => winSpec_sum hp (winSpecLo_best (ha i) (hx i)).2.2)
  have h₂ := binEval_mono (binEffects_psd L)
    (fun i => winSpec_sum hp (Nat.succ_le_succ (winSpecHi_best (hb i) (hy i)).2.2))
  convert (h₁.add (hi z hz hz')).add h₂ using 1
  abel

end QuantumCommon
