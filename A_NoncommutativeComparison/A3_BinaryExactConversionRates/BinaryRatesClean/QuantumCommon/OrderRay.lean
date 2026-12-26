import QuantumCommon.OrderEndpoint
import QuantumCommon.RootAttained
import QuantumCommon.Ray

/-! Exact multiples of a rational rate. The auxiliary pair may vary with
the block. At the critical value only a single finite matrix test remains. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

variable {t : ℝ}

theorem ordinary_root_upper (ha : A.PosSemidef) (hb : B.PosSemidef) (m : ℕ) :
    maximalMass A B m ≤ commonRoot A B ^ m :=
  (trace_le_root (tpow_psd ha m) (tpow_psd hb m)
    (common_trace_max (tpow_psd ha m) (tpow_psd hb m)).1).trans_eq (root_tpow ha hb m)

theorem closed_block_bound (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (he : (n:ℝ)*log (x/y) = m*t)
    (h : sharedBlocks (crossPair x y) (binaryRows A B) n m) :
    x^n < commonRoot A (tiltRow B t)^m ∨
      (x^n = commonRoot A (tiltRow B t)^m ∧
        commonRoot A (tiltRow B t) ∈ commonTraces A (tiltRow B t)) := by
  by_cases hs : ∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ^ n < commonProfile A B s ^ m
  · exact Or.inl (strict_edge_scaled hx.1 hy.1 ha hb he hs)
  push Not at hs
  obtain ⟨s,hs,hge⟩ := hs
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  have hh := shared_profile_order_all (crossLeft_state hx') (crossRight_state hy') ha hb h s hs
  rw [cross_profile hx' hy' hs] at hh
  have hu := (cross_to_mass hx hy ha hb he).mp
    ((closed_order_cancel hx hy ha hb hm hs (le_antisymm hh hge)).mp h)
  have hb' := tiltRow_psd hb.1 t
  rcases (hu.trans (ordinary_root_upper ha.1 hb' m)).lt_or_eq with hl|eq
  · exact Or.inl hl
  exact Or.inr ⟨eq,(mass_saturation ha.1 hb' hm).mp (eq ▸ hu)⟩

theorem closed_ray (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (he : (n:ℝ)*log (x/y) = m*t) :
    let R := commonRoot A (tiltRow B t)
    let test := x^n < R^m ∨ (x^n = R^m ∧ R ∈ commonTraces A (tiltRow B t))
    let X := crossPair x y
    let Y := binaryRows A B
    (test ↔ ∃ k : ℕ, 0 < k ∧ sharedBlocks X Y (k*n) (k*m)) ∧
    (test ↔ ∀ᶠ k : ℕ in atTop, plainBlocks X Y (k*n) (k*m)) := by
  intro R test X Y
  have hb' := tiltRow_psd hb.1 t
  have hR : 0 ≤ R := psd_root_nn ha.1 hb'
  have ek (k : ℕ) : ((k*n:ℕ):ℝ)*log (x/y) = ((k*m:ℕ):ℝ)*t := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,he,mul_assoc]
  have f : test → ∀ᶠ k : ℕ in atTop, plainBlocks X Y (k*n) (k*m) := by
    rintro (hlt|⟨eq,hw⟩)
    · filter_upwards [strict_mass_eventually hx.1 ha.1 hb' hm hlt] with k hk
      exact (cross_to_mass hx hy ha hb (ek k)).mpr hk.le
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    exact (critical_ray hx hy ha hb hm he eq hk).mpr ((root_square_test ha.1 hb').mp hw)
  have g (h : ∀ᶠ k : ℕ in atTop, plainBlocks X Y (k*n) (k*m)) :
      ∃ k : ℕ, 0 < k ∧ sharedBlocks X Y (k*n) (k*m) := by
    obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (0:ℕ)).and h).exists
    exact ⟨k,hk,ordinary_shared hk'⟩
  have b : (∃ k : ℕ, 0 < k ∧ sharedBlocks X Y (k*n) (k*m)) → test := by
    rintro ⟨k,hk,h⟩
    have h' := closed_block_bound hx hy ha hb (Nat.mul_pos hk hm) (ek k) h
    rw [Nat.mul_comm k n,Nat.mul_comm k m,pow_mul,pow_mul] at h'
    rcases h' with hlt|⟨eq,hw⟩
    · exact Or.inl (lt_of_not_ge fun hn =>
        hlt.not_ge (pow_le_pow_left₀ (pow_nonneg hR m) hn k))
    refine Or.inr ⟨?_,hw⟩
    exact le_antisymm
      (le_of_not_gt fun hn => (pow_lt_pow_left₀ hn (pow_nonneg hR m) hk.ne').ne eq.symm)
      (le_of_not_gt fun hn => (pow_lt_pow_left₀ hn (pow_pos hx.1 n).le hk.ne').ne eq)
  exact ⟨⟨fun h => g (f h),b⟩,⟨f,fun h => b (g h)⟩⟩

end QuantumCommon
