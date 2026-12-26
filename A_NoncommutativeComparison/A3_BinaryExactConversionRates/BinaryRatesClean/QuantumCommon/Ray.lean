import QuantumCommon.InteriorTight

/-! For an erasure source a single tight interior comparison under an
exact conversion forces equality at every order. If both endpoints
are strict, the existence of any assisted multiple is decided exactly. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real Filter
open scoped ComplexOrder
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
  {x y s : ℝ} {n m : ℕ}

theorem tight_quantum_flat (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : edgeSeg x y s ^ n = commonProfile A B s ^ m)
    (h : sharedBlocks (crossPair x y) (binaryRows A B) n m) :
    ∀ r ∈ Set.Icc (0:ℝ) 1, edgeSeg x y r ^ n = commonProfile A B r ^ m := by
  let t := (n:ℝ)*log (x/y)/m
  have he : (n:ℝ)*log (x/y) = m*t :=
    (mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0)).symm
  intro r hr
  have he' := edge_match hx.1 hy.1 ha.1 hb.1 ⟨hs.1.le,hs.2.le⟩ he ht
  rw [← (tight_profile_mass hx hy ha hb hm hs he ht h).1 r hr] at he'
  obtain ⟨V,a,b,hv,h₁,h₂,ea,eb⟩ := exists_psd_pair ha.1 hb.1
  have e' : commonProfile A (tiltRow B t) r = exp (r*t) * commonProfile A B r := by
    rw [profile_eq hv h₁ h₂ ea eb hr,← scaled_pressure]
    exact profile_eq hv h₁ (fun i => mul_nonneg (exp_pos _).le (h₂ i)) ea (scaled_diag eb t) hr
  rw [e',mul_pow,← exp_nat_mul] at he'
  rw [edgeSeg,ite_eq_left ⟨hx.1,hy.1⟩,mul_pow,← exp_nat_mul,he',mul_right_comm,← exp_add]
  rw [log_div hy.1.ne' hx.1.ne']
  rw [log_div hx.1.ne' hy.1.ne'] at he
  rw [show (m:ℝ)*(r*t) + n*(r*(log y-log x)) = 0 by
    linear_combination -r * he,exp_zero,one_mul]

theorem strict_of_ends (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (h₀ : edgeSeg x y 0 ^ n < commonProfile A B 0 ^ m)
    (h₁ : edgeSeg x y 1 ^ n < commonProfile A B 1 ^ m)
    (h : sharedBlocks (crossPair x y) (binaryRows A B) n m) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ^ n < commonProfile A B s ^ m := by
  intro s hs
  rcases hs.1.eq_or_lt with e|l
  · rwa [← e]
  rcases hs.2.eq_or_lt with e|u
  · rwa [e]
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  have hle := shared_profile_order_all (crossLeft_state hx') (crossRight_state hy') ha hb h s hs
  rw [cross_profile hx' hy' hs] at hle
  exact hle.lt_of_ne fun e =>
    h₀.ne (tight_quantum_flat hx hy ha hb hm ⟨l,u⟩ e h 0 ⟨le_rfl,zero_le_one⟩)

theorem strict_ray_iff (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hm : 0 < m)
    (h₀ : edgeSeg x y 0 ^ n < commonProfile A B 0 ^ m)
    (h₁ : edgeSeg x y 1 ^ n < commonProfile A B 1 ^ m) :
    let test := ∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ^ n < commonProfile A B s ^ m
    let X := crossPair x y
    let Y := binaryRows A B
    (test ↔ ∃ k : ℕ, 0 < k ∧ sharedBlocks X Y (k*n) (k*m)) ∧
    (test ↔ ∀ᶠ k : ℕ in atTop, plainBlocks X Y (k*n) (k*m)) := by
  intro test X Y
  have f : test → ∀ᶠ k : ℕ in atTop, plainBlocks X Y (k*n) (k*m) :=
    cross_to_eventually hx hy ha hb hm
  have g (h : ∀ᶠ k : ℕ in atTop, plainBlocks X Y (k*n) (k*m)) :
      ∃ k : ℕ, 0 < k ∧ sharedBlocks X Y (k*n) (k*m) := by
    obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (0:ℕ)).and h).exists
    exact ⟨k,hk,ordinary_shared hk'⟩
  have b : (∃ k : ℕ, 0 < k ∧ sharedBlocks X Y (k*n) (k*m)) → test := by
    rintro ⟨k,hk,h⟩
    have lift (s : ℝ) (e : edgeSeg x y s ^ n < commonProfile A B s ^ m) :
        edgeSeg x y s ^ (k*n) < commonProfile A B s ^ (k*m) := by
      have hpos : 0 < edgeSeg x y s := by
        rw [edgeSeg,ite_eq_left ⟨hx.1,hy.1⟩]
        exact mul_pos hx.1 (exp_pos _)
      rw [Nat.mul_comm k n,Nat.mul_comm k m,pow_mul,pow_mul]
      exact pow_lt_pow_left₀ e (pow_pos hpos n).le hk.ne'
    intro s hs
    have u := strict_of_ends hx hy ha hb (Nat.mul_pos hk hm) (lift 0 h₀) (lift 1 h₁) h s hs
    rw [Nat.mul_comm k n,Nat.mul_comm k m,pow_mul,pow_mul] at u
    exact lt_of_not_ge fun he => u.not_ge
      (pow_le_pow_left₀ (pow_nonneg (profile_nn ha.1 hb.1 s hs) m) he k)
  exact ⟨⟨fun h => g (f h),b⟩,⟨f,fun h => b (g h)⟩⟩

end QuantumCommon
