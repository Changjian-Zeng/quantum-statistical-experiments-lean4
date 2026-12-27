import CbsPeriodRows

/-! The gcd of all critical indices gives the exact eventual period. -/
namespace CriticalBlockStructure
open QuantumCommon
variable {F : ℕ → ℕ → Prop} {p q k g d : ℕ} {f : ℕ → ℕ}

private theorem peak_repeated (hs : BlockStable F) (hp : Peak F (q*k) (p*k)) (N : ℕ) :
    F (q*(k*N)) (p*(k*N)) := by
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact repeat_block hs hp.2.2.1 N

private theorem period_denominator (hs : BlockStable F) (hp : Peak F (q*k) (p*k))
    (hc : Nat.Coprime p q) (hf : ∀ n m, F n m ↔ m ≤ f n)
    (hd : TailPeriod (Deficit p q f) d) : q ∣ d := by
  obtain ⟨N, hN⟩ := hd
  have hn : N ≤ q*(k*N) := by
    rw [← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left N hp.1
  have hz := (index_zero hp hf).mp (peak_repeated hs hp N)
  have hz' := (hN _ hn).trans hz
  exact (Nat.dvd_add_iff_right (dvd_mul_right q (k*N))).mpr (zero_divisible hp hc hf hz')

private theorem zero_tail (hs : BlockStable F) (hp : Peak F (q*k) (p*k))
    (hf : ∀ n m, F n m ↔ m ≤ f n) (hd : TailPeriod (Deficit p q f) d)
    (hall : ∀ n, Deficit p q f n = 0 → d ∣ n) :
    ∃ N, ∀ n, N ≤ n → (Deficit p q f n = 0 ↔ d ∣ n) := by
  obtain ⟨N, hN⟩ := hd
  have hn : N ≤ q*(k*N) := by
    rw [← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left N hp.1
  have hz := (index_zero hp hf).mp (peak_repeated hs hp N)
  refine ⟨q*(k*N), fun n h => ⟨hall n, fun hdn => ?_⟩⟩
  obtain ⟨j, hj⟩ := Nat.dvd_sub hdn (hall _ hz)
  have hne : n = q*(k*N)+d*j := by omega
  rw [hne, shift_multiple hN hn j, hz]

private theorem index_gcd (hall : ∀ j, F (q*j) (p*j) → g ∣ j)
    (ht : ∃ N, ∀ j, N ≤ j → (F (q*j) (p*j) ↔ g ∣ j)) (hg : 0 < g) :
    IndexGcd F p q g := by
  obtain ⟨N, hN⟩ := ht
  have hn := Nat.le_mul_of_pos_left N hg
  have h₁ := (hN (g*N) hn).mpr (dvd_mul_right g N)
  have h₂ := (hN (g*N+g) (by omega)).mpr (dvd_add (dvd_mul_right g N) dvd_rfl)
  exact ⟨hall, fun _ h => (Nat.dvd_add_iff_right (h _ h₁)).mpr (h _ h₂)⟩

private theorem class_minima (hs : BlockStable F) (hp : Peak F (q*k) (p*k))
    (hf : ∀ n m, F n m ↔ m ≤ f n) (hd : 0 < q*g)
    (hper : TailPeriod (Deficit p q f) (q*g))
    (hz : ∃ N, ∀ n, N ≤ n → (Deficit p q f n = 0 ↔ q*g ∣ n)) :
    ∃ N, ∀ n, N ≤ n → ∀ r, r ≡ n [MOD q*g] → Deficit p q f n ≤ Deficit p q f r := by
  obtain ⟨N, hN⟩ := hper
  obtain ⟨M, hM⟩ := hz
  refine ⟨N, fun n hn r hr => ?_⟩
  let u := n + q*g*(r+M)
  have hu : r+M ≤ u := (Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_left _ _)
  have he : n ≡ u [MOD q*g] := (Nat.add_mul_mod_self_left n (q*g) (r+M)).symm
  have hdiv := (Nat.modEq_iff_dvd' (show r ≤ u by omega)).mp (hr.trans he)
  have hzero := (hM (u-r) (by omega)).mpr hdiv
  obtain ⟨j, hj⟩ := dvd_trans (dvd_mul_right q g) hdiv
  rw [hj] at hzero
  have h := critical_decline hs hf ((index_zero hp hf).mpr hzero) r
  rw [show r+q*j = u by omega] at h
  rw [← shift_multiple hN hn (r+M)]
  exact h

/-- The critical indices eventually consist of all multiples of their gcd.
The least eventual period of the deficit is the reduced denominator times this gcd. -/
theorem period_law (hs : BlockStable F) (hp : Peak F (q*k) (p*k))
    (hc : Nat.Coprime p q) : ∃ (f : ℕ → ℕ) (g : ℕ), PeriodLaw F p q f g := by
  obtain ⟨f, hf⟩ := max_rows hs hp
  obtain ⟨d, hleast, hper⟩ := period_exists
    ⟨q*k, hp.1, critical_period hs hp hf hp.2.2.1⟩
  obtain ⟨g, rfl⟩ := period_denominator hs hp hc hf hleast.1.2
  have hq := Nat.pos_of_mul_pos_right hp.1
  have hg := Nat.pos_of_mul_pos_left hleast.1.1
  have hall (j : ℕ) (hj : F (q*j) (p*j)) : g ∣ j :=
    Nat.dvd_of_mul_dvd_mul_left hq ((hper _).mp (critical_period hs hp hf hj))
  have hzero (n : ℕ) (hz : Deficit p q f n = 0) : q*g ∣ n := by
    obtain ⟨j, rfl⟩ := zero_divisible hp hc hf hz
    exact (Nat.mul_dvd_mul_iff_left hq).mpr (hall j ((index_zero hp hf).mpr hz))
  have hz := zero_tail hs hp hf hleast.1.2 hzero
  have hindices : ∃ N, ∀ j, N ≤ j → (F (q*j) (p*j) ↔ g ∣ j) := by
    obtain ⟨N, hN⟩ := hz
    refine ⟨N, fun j hj => ?_⟩
    rw [index_zero hp hf, hN _ (hj.trans (Nat.le_mul_of_pos_left j hq)),
      Nat.mul_dvd_mul_iff_left hq]
  exact ⟨f, g, hf, hg, index_gcd hall hindices hg, hindices, hper, hleast, hz,
    class_minima hs hp hf hleast.1.1 hleast.1.2 hz⟩

end CriticalBlockStructure
