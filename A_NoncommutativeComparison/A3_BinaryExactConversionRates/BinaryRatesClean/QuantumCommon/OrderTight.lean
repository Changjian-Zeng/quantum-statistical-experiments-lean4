import QuantumCommon.OrderComparison
import QuantumCommon.OrderRay

/-! Closed-order comparison and the exact ray test for nonorthogonal
auxiliary states. The coefficient from each pair is uniform in the
number of repetitions, even with a singular target. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real Filter
open scoped ComplexOrder
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    {x y s t : ℝ} {n m : ℕ}

theorem overlap_ray_all (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B)
    (he : (n:ℝ)*log (x/y) = m*t)
    (h : overlapBlocks (crossPair x y) (binaryRows A B) n m) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * (x^n)^k ≤ maximalMass A (tiltRow B t) (m*k) := by
  obtain ⟨κ,f,d,K,L,hk,hl,hs,hf⟩ := h
  obtain ⟨c,hp,hc⟩ := overlap_factor hk hl hs
  have hu := crossLeft_state (x := x) ⟨hx.1.le,hx.2⟩
  have hv := crossRight_state (x := y) ⟨hy.1.le,hy.2⟩
  have h₁ : ∀ i, (crossPair x y i).trace = 1 := by
    intro i
    fin_cases i
    · exact hu.2
    · exact hv.2
  have h₂ : ∀ i, (binaryRows A B i).trace = 1 := by
    intro i
    fin_cases i
    · exact ha.2
    · exact hb.2
  have stab := fixed_stable (crossPair x y) (binaryRows A B) (binaryRows K L) h₁ h₂
  refine ⟨c,hp,fun k => ?_⟩
  have he' : (↑(n*k:ℕ):ℝ)*log (x/y) = (↑(m*k:ℕ):ℝ)*t := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_right_comm,he,mul_right_comm]
  have hx' : x^(n*k) ≤ maximalMass (crossLeft x) (tiltRow (crossRight y) (log (x/y))) (n*k) :=
    (cross_to_mass hx hy hu hv (n := n*k) (m := n*k) (t := log (x/y)) rfl).mp
      (exact_id (fun i => tensorPowerMat (crossPair x y i) (n*k)))
  rw [mul_comm,← pow_mul]
  exact (mul_le_mul_of_nonneg_right hx' hp.le).trans
    (hc hu.1 (tiltRow_psd hv.1 _) ha.1 (tiltRow_psd hb.1 _) (scaled_block he' (repeat_block stab hf k)))

theorem overlap_tight_mass (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) {t : ℝ} (he : (n:ℝ)*log (x/y) = m*t)
    (ht : edgeSeg x y s ^ n = commonProfile A B s ^ m)
    (h : overlapBlocks (crossPair x y) (binaryRows A B) n m) :
    (∀ r ∈ Set.Icc (0:ℝ) 1, commonProfile A (tiltRow B t) r = commonProfile A (tiltRow B t) s) ∧
    (∀ k, maximalMass A (tiltRow B t) k = commonProfile A (tiltRow B t) s ^ k) := by
  have hs' : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have hx' := edge_match hx.1 hy.1 ha.1 hb.1 hs' he ht
  have hb' := tiltRow_psd hb.1 t
  have hp : 0 < commonProfile A (tiltRow B t) s := by
    rcases (profile_nn ha.1 hb' s hs').eq_or_lt with h₀|h₀
    · have hxp := pow_pos hx.1 n
      rw [hx',← h₀,zero_pow hm.ne'] at hxp
      exact False.elim (lt_irrefl _ hxp)
    · exact h₀
  obtain ⟨c,hc,hL⟩ := overlap_ray_all hx hy ha hb he h
  apply interior_rigidity ha.1 hb' hs hp hc
  intro N
  refine ⟨m*N,Nat.le_mul_of_pos_left N hm,?_⟩
  have g := hL N
  rwa [hx',← pow_mul] at g

theorem overlap_interior_cancel (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : edgeSeg x y s ^ n = commonProfile A B s ^ m) :
    overlapBlocks (crossPair x y) (binaryRows A B) n m ↔
      plainBlocks (crossPair x y) (binaryRows A B) n m := by
  refine ⟨fun h => ?_,fun h => overlap_contains_shared (ordinary_shared h)⟩
  let t := (n:ℝ)*log (x/y)/m
  have he : (n:ℝ)*log (x/y) = m*t :=
    (mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0)).symm
  apply (cross_to_mass hx hy ha hb he).mpr
  rw [(overlap_tight_mass hx hy ha hb hm hs he ht h).2 m]
  exact (edge_match hx.1 hy.1 ha.1 hb.1 ⟨hs.1.le,hs.2.le⟩ he ht).le


theorem overlap_closed_cancel (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : edgeSeg x y s ^ n = commonProfile A B s ^ m) :
    overlapBlocks (crossPair x y) (binaryRows A B) n m ↔
      plainBlocks (crossPair x y) (binaryRows A B) n m := by
  rcases hs.1.eq_or_lt with e|l
  · subst s
    rw [edgeSeg,ite_eq_left ⟨hx.1,hy.1⟩,zero_mul,exp_zero,mul_one] at ht
    exact nonorth_endpoint_cancel hx hy ha hb (Or.inl ht)
  rcases hs.2.eq_or_lt with e|u
  · subst s
    rw [edgeSeg,ite_eq_left ⟨hx.1,hy.1⟩,one_mul,exp_log (div_pos hy.1 hx.1),
      mul_div_cancel₀ _ hx.1.ne'] at ht
    exact nonorth_endpoint_cancel hx hy ha hb (Or.inr ht)
  exact overlap_interior_cancel hx hy ha hb hm ⟨l,u⟩ ht


theorem overlap_block_bound (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (he : (n:ℝ)*log (x/y) = m*t)
    (h : overlapBlocks (crossPair x y) (binaryRows A B) n m) :
    x^n < commonRoot A (tiltRow B t)^m ∨
      (x^n = commonRoot A (tiltRow B t)^m ∧
        commonRoot A (tiltRow B t) ∈ commonTraces A (tiltRow B t)) := by
  by_cases hs : ∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ^ n < commonProfile A B s ^ m
  · exact Or.inl (strict_edge_scaled hx.1 hy.1 ha hb he hs)
  push Not at hs
  obtain ⟨s,hs,hge⟩ := hs
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  have hh := overlap_profile_order_all (crossLeft_state hx') (crossRight_state hy') ha hb h s hs
  rw [cross_profile hx' hy' hs] at hh
  have hu := (cross_to_mass hx hy ha hb he).mp
    ((overlap_closed_cancel hx hy ha hb hm hs (le_antisymm hh hge)).mp h)
  have hb' := tiltRow_psd hb.1 t
  rcases (hu.trans (ordinary_root_upper ha.1 hb' m)).lt_or_eq with hl|eq
  · exact Or.inl hl
  exact Or.inr ⟨eq,(mass_saturation ha.1 hb' hm).mp (eq ▸ hu)⟩

theorem overlap_ray (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (he : (n:ℝ)*log (x/y) = m*t) :
    let R := commonRoot A (tiltRow B t)
    let test := x^n < R^m ∨ (x^n = R^m ∧ R ∈ commonTraces A (tiltRow B t))
    let X := crossPair x y
    let Y := binaryRows A B
    (test ↔ ∃ k : ℕ, 0 < k ∧ overlapBlocks X Y (k*n) (k*m)) ∧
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
      ∃ k : ℕ, 0 < k ∧ overlapBlocks X Y (k*n) (k*m) := by
    obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (0:ℕ)).and h).exists
    exact ⟨k,hk,overlap_contains_shared (ordinary_shared hk')⟩
  have b : (∃ k : ℕ, 0 < k ∧ overlapBlocks X Y (k*n) (k*m)) → test := by
    rintro ⟨k,hk,h⟩
    have h' := overlap_block_bound hx hy ha hb (Nat.mul_pos hk hm) (ek k) h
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
