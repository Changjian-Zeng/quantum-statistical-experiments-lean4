import QuantumSpectral.SliceFrequentPSD

/-! Sparse good degrees describe the upper-limit operational cut. No positive
density or bounded-gap condition is imposed on those degrees. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {I J : Type} [Nonempty I] [Nonempty J]
  {X : I → Space m} {Y : J → Space m}
  (kx : IsCompact (range X)) (ky : IsCompact (range Y))
  (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)

include kx ky hx hy

theorem occ_poly_psd (o : Bool) (d r : ℝ) :
    (d:EReal) < compactRate X Y o r ↔
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ Occ o (fun n =>
        Decomposes (leftDomain (rootAt d '' range X))
          (rightDomain (rootAt r '' range Y)) n (q^n)) := by
  rw [occ_loss_psd kx ky hx hy]
  have hs : ∀ H ∈ range X, H.PosSemidef := forall_mem_range.mpr hx
  have hr : ∀ G ∈ range Y, G.PosSemidef := forall_mem_range.mpr hy
  constructor
  · rintro ⟨q,hq,hu,ok⟩
    refine ⟨q,hq,hu,ok.mono ?_⟩
    intro n hn
    apply slice_back_at_psd kx ky (range_nonempty X) (range_nonempty Y)
      hs hr d r (pow_pos hq n).le
    rwa [← pow_mul,Nat.mul_comm n 2]
  · rintro ⟨q,hq,hu,ok⟩
    obtain ⟨t,ht,htu⟩ := exists_between hu
    have grow := eventual_power_le (pow_pos hq 2)
      (pow_lt_pow_left₀ ht hq.le (by decide : 2 ≠ 0)) (2*m^2) 4
    refine ⟨t,hq.trans ht,htu,(ok.and_eventually grow).mono ?_⟩
    intro n hn
    refine (polynomial_upper_psd (range_nonempty X) (range_nonempty Y) hs hr hn.1).trans ?_
    rw [overhead,pow_right_comm q n 2,pow_mul t 2 n]
    exact hn.2

theorem frequent_poly_psd (d r : ℝ) :
    (d:EReal) < compactRate X Y true r ↔
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ᶠ n : ℕ in atTop,
        Decomposes (leftDomain (rootAt d '' range X))
          (rightDomain (rootAt r '' range Y)) n (q^n) :=
  occ_poly_psd kx ky hx hy true d r

theorem eventual_poly_psd (d r : ℝ) :
    (d:EReal) < compactRate X Y false r ↔
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ n : ℕ in atTop,
        Decomposes (leftDomain (rootAt d '' range X))
          (rightDomain (rootAt r '' range Y)) n (q^n) :=
  occ_poly_psd kx ky hx hy false d r

theorem rates_agree_iff_promote_psd (r : ℝ) :
    compactRate X Y true r = compactRate X Y false r ↔
      ∀ d : ℝ, (∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ᶠ n : ℕ in atTop,
        Decomposes (leftDomain (rootAt d '' range X))
          (rightDomain (rootAt r '' range Y)) n (q^n)) →
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ᶠ n : ℕ in atTop,
          Decomposes (leftDomain (rootAt d '' range X))
            (rightDomain (rootAt r '' range Y)) n (t^n) := by
  constructor
  · intro h d
    rw [← frequent_poly_psd kx ky hx hy,← eventual_poly_psd kx ky hx hy,h]
    exact id
  · intro promote
    refine cuts_equal fun d => ?_
    rw [frequent_poly_psd kx ky hx hy,eventual_poly_psd kx ky hx hy]
    exact ⟨promote d,fun ⟨q,hq,hu,ev⟩ => ⟨q,hq,hu,ev.frequently⟩⟩

end QuantumSpectral

#print axioms QuantumSpectral.occ_poly_psd
#print axioms QuantumSpectral.frequent_poly_psd
#print axioms QuantumSpectral.eventual_poly_psd
#print axioms QuantumSpectral.rates_agree_iff_promote_psd
