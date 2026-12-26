import QuantumCommon.OrderComparison
import QuantumCommon.SingularPairPure
import QuantumCommon.Operational

/-! A unit endpoint leaves no room for a strict increase of the
corresponding order. Exact cancellation includes empty input and output. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    {x y r : ℝ}

theorem unit_overlap_iff (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hor : x = 1 ∨ y = 1)
    (n m : ℕ) : overlapBlocks (crossPair x y) (binaryRows A B) n m ↔
      plainBlocks (crossPair x y) (binaryRows A B) n m := by
  refine ⟨?_,fun h => overlap_contains_shared (ordinary_shared h)⟩
  intro h
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  have hu := overlap_profile_order_all (crossLeft_state hx') (crossRight_state hy') ha hb h
  have h₀ (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : commonProfile A B s ^ m ≤ 1 :=
    pow_le_one₀ (profile_nn ha.1 hb.1 _ hs) (profile_le_one ha hb hs)
  obtain ⟨ex,ey⟩ := cross_endpoint hx hy
  have he : x^n = commonProfile A B 0 ^ m ∨ y^n = commonProfile A B 1 ^ m := by
    rcases hor with hx1 | hy1
    · have hs := Set.left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
      have h' := hu 0 hs
      rw [ex] at h'
      exact Or.inl (le_antisymm h' (by rw [hx1,one_pow]; exact h₀ _ hs))
    · have hs := Set.right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
      have h' := hu 1 hs
      rw [ey] at h'
      exact Or.inr (le_antisymm h' (by rw [hy1,one_pow]; exact h₀ _ hs))
  exact (nonorth_endpoint_cancel hx hy ha hb he).mp h

omit [Fintype I] [DecidableEq I] in
theorem unit_order_down (hy : y ∈ Set.Ioc (0:ℝ) 1) (ha : A.PosSemidef)
    {u : ℝ} (hu : 0 < u) (hur : u ≤ r)
    (h : (B - (exp (log y / r):ℂ) • A).PosSemidef) :
    (B - (exp (log y / u):ℂ) • A).PosSemidef := by
  have hle : exp (log y / u) ≤ exp (log y / r) := by
    rw [Real.exp_le_exp,div_le_div_iff₀ hu (hu.trans_le hur)]
    exact mul_le_mul_of_nonpos_left hur (Real.log_nonpos hy.1.le hy.2)
  have hd := ha.smul (show (0:ℂ) ≤ (exp (log y / r):ℂ) - (exp (log y / u):ℂ)
    by exact_mod_cast sub_nonneg.mpr hle)
  rw [sub_smul] at hd
  simpa only [sub_add_sub_cancel] using h.add hd

end QuantumCommon
