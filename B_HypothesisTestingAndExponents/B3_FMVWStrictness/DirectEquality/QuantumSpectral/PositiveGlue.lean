import QuantumSpectral.PositiveValue
import QuantumSpectral.StrongCover
import QuantumSpectral.ReadoutMix

namespace QuantumSpectral.Positive
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {S T : Set (Space m)} {r a : ℝ}

private theorem exp_block {n q N : ℕ} (h : n * q = N) (x : ℝ) :
    Real.exp (-(n:ℝ)*x) ^ q = Real.exp (-(N:ℝ)*x) := by
  rw [← Real.exp_nat_mul, ← h, Nat.cast_mul]
  congr 1
  ring

/-- Repeat each test separately to a common length and then average the effects. -/
theorem strong_finite_mix (hs : StateFamily S) (ht : PositiveFamily T)
    {k : ℕ} (hk : 0 < k) {n : Fin k → ℕ} {f : Fin k → Space m → ℝ}
    (tests : ∀ i, 0 < n i ∧ Readout m (n i) (f i) ∧
      ∀ Z ∈ T, f i Z ≤ Real.exp (-(n i : ℝ)*r))
    (hit : ∀ Z ∈ S, ∃ i, Real.exp (-(n i : ℝ)*a) ≤ f i Z)
    {N : ℕ} (hd : ∀ i, n i ∣ N) :
    StrongFeasible S T N r ((1 / (k:ℝ)) * Real.exp (-(N:ℝ)*a)) := by
  have _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  let q (i) := N / n i
  have length (i) : n i * q i = N := Nat.mul_div_cancel' (hd i)
  let F (i : Fin k) (Z : Space m) := f i Z ^ q i
  have read (i) : Readout m N (F i) := by
    have h := (tests i).2.1.pow (q i)
    rw [length i] at h
    exact h
  have mix := readout_avg read
  rw [Fintype.card_fin] at mix
  refine ⟨_,mix,?_,?_⟩
  · intro Z hZ
    obtain ⟨i,hi⟩ := hit Z hZ
    have lo : Real.exp (-(N:ℝ)*a) ≤ F i Z :=
      (exp_block (length i) a).symm.le.trans
        (pow_le_pow_left₀ (Real.exp_pos _).le hi (q i))
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (lo.trans
      (Finset.single_le_sum (f := fun j => F j Z)
        (fun j _ => (read j).nonneg (hs.2 Z hZ).1) (Finset.mem_univ i))) kp.le
  · intro Z hZ
    have hi (i) : F i Z ≤ Real.exp (-(N:ℝ)*r) :=
      (pow_le_pow_left₀ ((tests i).2.1.nonneg (ht.pos Z hZ))
        ((tests i).2.2 Z hZ) (q i)).trans_eq (exp_block (length i) r)
    apply (div_le_iff₀ kp).mpr
    calc
      _ ≤ ∑ _i : Fin k, Real.exp (-(N:ℝ)*r) := Finset.sum_le_sum fun i _ => hi i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- One family of common tests at all multiples of a fixed positive length.
The loss in success is a single constant independent of the multiple. -/
theorem strong_cover (hs : StateFamily S) (ht : PositiveFamily T) (hc : IsCompact S)
    (h : ∀ Z ∈ S, ∃ n : ℕ, 0 < n ∧ ∃ p : ℝ, Real.exp (-(n:ℝ)*a) < p ∧
      StrongFeasible {Z} T n r p) :
    ∃ M : ℕ, 0 < M ∧ ∃ c : ℝ, 0 < c ∧ ∀ l : ℕ,
      StrongFeasible S T (M*l) r (c*Real.exp (-((M*l:ℕ):ℝ)*a)) := by
  obtain ⟨k,hk,n,f,tests,hit⟩ := finite_strong_cover hs hc h
  let M := ∏ i, n i
  have pos : 0 < M := Finset.prod_pos fun i _ => (tests i).1
  have dvd (i) : n i ∣ M := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  refine ⟨M,pos,1 / (k:ℝ),by positivity,fun l => ?_⟩
  exact strong_finite_mix hs ht hk tests
    (fun Z hZ => (hit Z hZ).imp fun _ hi => hi.le)
    (fun i => dvd_mul_of_dvd_left (dvd i) l)

end QuantumSpectral.Positive
