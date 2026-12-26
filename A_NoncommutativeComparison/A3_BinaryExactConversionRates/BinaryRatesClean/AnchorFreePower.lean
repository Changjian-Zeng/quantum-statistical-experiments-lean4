import AnchorFree

noncomputable section
namespace AnchorRates
open Set Filter
set_option maxHeartbeats 1400000

variable {A : Type*} [CommRing A] [Algebra ℝ A] {S K : Set A} {x y z w : A}
    {ρ : A →ₐ[ℝ] ℝ} {t r : ℝ}

theorem free_mul_mem (m : FreeCone S K) (hx : x ∈ S) (n : ℕ) : x^n ∈ S := by
  induction n with
  | zero => simpa only [pow_zero] using m.one
  | succ n ih => rw [pow_succ]; exact m.mul ih hx

theorem free_repeat (b : OrderBase K (1:A)) (m : FreeCone S K)
    (hx : x ∈ S) (hy : y ∈ S) (h : z * (y-x) ∈ K) (n : ℕ) :
    z * (y^n - x^n) ∈ K := by
  induction n with
  | zero => simpa using b.zero
  | succ n ih =>
    have k := b.add (m.stable y hy _ ih) (m.stable _ (free_mul_mem m hx n) _ h)
    rw [show z * (y^(n+1) - x^(n+1)) = y * (z * (y^n - x^n)) + x^n * (z * (y-x)) by
      rw [pow_succ,pow_succ]; ring]
    exact k

theorem free_scalar_power (x : A) (a : ℝ) (n : ℕ) :
    (Real.exp a • x)^n = Real.exp ((n:ℝ)*a) • x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,smul_mul_assoc,mul_smul_comm,smul_smul,Nat.cast_succ,add_mul,
      one_mul,Real.exp_add,pow_succ]

theorem free_finish (d : FreeData S K) (hx : x ∈ S) (hy : y ∈ S)
    {a b : ℝ} (lo : z - Real.exp a • (1:A) ∈ K) (hi : Real.exp b • (1:A) - z ∈ K)
    (h : z * (Real.exp t • y - x) ∈ K) (n : ℕ) :
    Real.exp ((n:ℝ)*t+b-a) • y^n - x^n ∈ K := by
  have f : Real.exp t • y ∈ S := d.cone.smul (Real.exp_pos _).le hy
  have p := free_repeat d.base d.cone hx f h n
  have k := d.base.add (d.base.add (d.cone.stable _ (free_mul_mem d.cone hx n) _ lo) p)
    (d.cone.stable _ (free_mul_mem d.cone f n) _ hi)
  have v : Real.exp b • (Real.exp t • y)^n - Real.exp a • x^n ∈ K := by
    simp only [mul_sub,mul_smul_comm,mul_one] at k
    rw [mul_comm (x^n) z,mul_comm ((Real.exp t • y)^n) z] at k
    convert k using 1
    abel
  have w := d.base.smul (Real.exp_pos (-a)).le v
  rw [smul_sub,smul_smul,smul_smul,← Real.exp_add,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,one_smul,free_scalar_power,smul_smul,← Real.exp_add] at w
  rwa [show (n:ℝ)*t+b-a = -a+b+(n:ℝ)*t by ring]

theorem free_aux (d : FreeData S K)
    (test : ∀ ρ : A →ₐ[ℝ] ℝ, FreeRead S K ρ → ρ x < Real.exp t * ρ y) :
    ∃ z ∈ S, z ≠ 0 ∧ z * (Real.exp t • y - x) ∈ K := by
  by_contra! fail
  obtain ⟨ρ,p,h⟩ := free_separate d.base d.cone fail
  rw [map_sub,map_smul,smul_eq_mul,sub_nonpos] at h
  exact (test ρ p).not_ge h

theorem free_powers_above (d : FreeData S K) (hx : x ∈ S) (hy : y ∈ S) (ny : y ≠ 0)
    (test : ∀ ρ : A →ₐ[ℝ] ℝ, FreeRead S K ρ → ρ x ≤ Real.exp r * ρ y) (lt : r < t) :
    ∀ᶠ n : ℕ in atTop, Real.exp ((n:ℝ)*t) • y^n - x^n ∈ K := by
  obtain ⟨c,pc,qc⟩ := exists_between lt
  have strict (ρ : A →ₐ[ℝ] ℝ) (h : FreeRead S K ρ) : ρ x < Real.exp c * ρ y :=
    (test ρ h).trans_lt (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr pc)
      (free_pos h (d.box y hy ny)))
  obtain ⟨z,hz,nz,p⟩ := free_aux d strict
  obtain ⟨a,b,lo,hi⟩ := d.box z hz nz
  obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)/(t-c))
  filter_upwards [eventually_ge_atTop N] with n hn
  have up : (n:ℝ)*c+b-a ≤ (n:ℝ)*t := by
    have g : (N:ℝ) ≤ n := by exact_mod_cast hn
    have l := (div_lt_iff₀ (sub_pos.mpr qc)).mp (hN.trans_le g)
    linarith
  have v := d.cone.stable _ (free_mul_mem d.cone hy n) _ d.base.unit
  rw [mul_one] at v
  have u := d.base.smul (sub_nonneg.mpr (Real.exp_le_exp.mpr up)) v
  rw [sub_smul] at u
  simpa only [sub_add_sub_cancel] using d.base.add u (free_finish d hx hy lo hi p n)

theorem free_powers (d : FreeData S K) (hx : x ∈ S) (hy : y ∈ S) (ny : y ≠ 0)
    (test : ∀ ρ : A →ₐ[ℝ] ℝ, FreeRead S K ρ → ρ x ≤ ρ y) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Real.exp ((n:ℝ)*η) • y^n - x^n ∈ K :=
  free_powers_above d hx hy ny (fun ρ h => by rw [Real.exp_zero,one_mul]; exact test ρ h) hη

theorem free_log_powers (d : FreeData S K) (hx : x ∈ S) (hy : y ∈ S)
    (nx : x ≠ 0) (ny : y ≠ 0)
    (test : ∀ ρ : A →ₐ[ℝ] ℝ, FreeRead S K ρ → Real.log (ρ x) - Real.log (ρ y) ≤ 0)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, Real.exp ((n:ℝ)*η) • y^n - x^n ∈ K :=
  free_powers d hx hy ny (fun ρ h => (Real.log_le_log_iff (free_pos h (d.box x hx nx))
    (free_pos h (d.box y hy ny))).mp (sub_nonpos.mp (test ρ h))) hη

end AnchorRates
#print axioms AnchorRates.free_mul_mem
#print axioms AnchorRates.free_repeat
#print axioms AnchorRates.free_scalar_power
#print axioms AnchorRates.free_finish
#print axioms AnchorRates.free_aux
#print axioms AnchorRates.free_powers_above
#print axioms AnchorRates.free_powers
#print axioms AnchorRates.free_log_powers