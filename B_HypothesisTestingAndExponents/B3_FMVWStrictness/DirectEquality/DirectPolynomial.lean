import QuantumSpectral.PolynomialLoss
import QuantumSpectral.AbsorbPowers

noncomputable section
namespace QuantumSpectral
open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m : ℕ} {S R : Set (Space m)}

theorem scaled_root_psd {H : Space m} (d : ℝ) (h : H.PosSemidef) :
    rootAt d H * (rootAt d H)ᴴ = (Real.exp d : ℂ) • H ∧
    (rootAt d H)ᴴ * rootAt d H = (Real.exp d : ℂ) • H := by
  have hp := h.smul (Complex.zero_lt_real.mpr (Real.exp_pos d)).le
  have hh : (rootAt d H)ᴴ = rootAt d H :=
    (CFC.sqrt_nonneg ((Real.exp d : ℂ) • H)).posSemidef.isHermitian
  rw [hh]
  have e := CFC.sqrt_mul_sqrt_self _ hp.nonneg
  exact ⟨e,e⟩

theorem left_root_psd (hs : IsPositiveFamily S) (d : ℝ) (n : ℕ) :
    leftWords (rootAt d '' S) n = blockRows S d n := by
  rw [leftWords,blockRows,Set.image_image]
  apply Set.image_congr
  intro X hx
  rw [(scaled_root_psd d (hs X hx)).1,word_scale]

theorem right_root_psd (hs : IsPositiveFamily S) (d : ℝ) (n : ℕ) :
    rightWords (rootAt d '' S) n = blockRows S d n := by
  rw [rightWords,blockRows,Set.image_image]
  apply Set.image_congr
  intro X hx
  rw [(scaled_root_psd d (hs X hx)).2,word_scale]

theorem polynomial_absorb (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      4 * overhead m n * Real.exp (-(n:ℝ)*ε)^2 ≤ Real.exp (-(n:ℝ)*ε) := by
  have e : Real.exp (-ε-ε) < Real.exp (-ε) := Real.exp_lt_exp.mpr (by linarith)
  filter_upwards [eventual_power_le (Real.exp_pos _) e (2*m^2) 4] with n h
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul] at h
  have a : (n:ℝ)*(-ε-ε) = -(n:ℝ)*ε + -(n:ℝ)*ε := by ring
  rw [a,Real.exp_add,← pow_two,mul_neg,← neg_mul] at h
  exact h

theorem polynomial_cuts (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : IsPositiveFamily S) (hr : IsPositiveFamily R) (o : Bool) (d r : ℝ) :
    (∃ ε : ℝ, 0 < ε ∧ Occ o (fun n =>
      Allows (blockRows S d n) (blockRows R r n) (Real.exp (-(n:ℝ)*ε)))) ↔
    ∃ ε : ℝ, 0 < ε ∧ Occ o (fun n =>
      Decomposes (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R))
        n (Real.exp (-(n:ℝ)*ε))) := by
  constructor
  · rintro ⟨ε,he,h⟩
    refine ⟨ε/2,by positivity,h.mono fun n hn => ?_⟩
    rw [← left_root_psd hs,← right_root_psd hr] at hn
    have a := to_polynomial (ns.image _) (nr.image _) hn
    have e : Real.sqrt (Real.exp (-(n:ℝ)*ε)) = Real.exp (-(n:ℝ)*(ε/2)) := by
      rw [← Real.sqrt_sq (Real.exp_pos (-(n:ℝ)*(ε/2))).le,pow_two,← Real.exp_add]
      congr 2
      ring
    rwa [e] at a
  rintro ⟨ε,he,h⟩
  refine ⟨ε,he,(h.and_eventually (polynomial_absorb m he)).mono fun n hn => ?_⟩
  rw [← left_root_psd hs,← right_root_psd hr]
  obtain ⟨T,ht,b⟩ := from_polynomial hn.1
  exact ⟨T,ht,fun A hA B hB => (b A hA B hB).trans hn.2⟩

theorem polynomial_cut (X Y : Fin 2 → Space m) (hx : ∀ i, (X i).PosSemidef)
    (hy : ∀ i, (Y i).PosSemidef) (d r : ℝ) :
    (∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop,
      Allows (blockRows (range X) d n) (blockRows (range Y) r n) (Real.exp (-(n:ℝ)*ε))) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop,
      Decomposes (leftDomain (rootAt d '' range X)) (rightDomain (rootAt r '' range Y))
        n (Real.exp (-(n:ℝ)*ε)) :=
  polynomial_cuts (range_nonempty X) (range_nonempty Y) (by rintro _ ⟨i,rfl⟩; exact hx i)
    (by rintro _ ⟨i,rfl⟩; exact hy i) true d r

theorem polynomial_cut_eventually (X Y : Fin 2 → Space m) (hx : ∀ i, (X i).PosSemidef)
    (hy : ∀ i, (Y i).PosSemidef) (d r : ℝ) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      Allows (blockRows (range X) d n) (blockRows (range Y) r n) (Real.exp (-(n:ℝ)*ε))) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      Decomposes (leftDomain (rootAt d '' range X)) (rightDomain (rootAt r '' range Y))
        n (Real.exp (-(n:ℝ)*ε)) :=
  polynomial_cuts (range_nonempty X) (range_nonempty Y) (by rintro _ ⟨i,rfl⟩; exact hx i)
    (by rintro _ ⟨i,rfl⟩; exact hy i) false d r

end QuantumSpectral

#print axioms QuantumSpectral.scaled_root_psd
#print axioms QuantumSpectral.left_root_psd
#print axioms QuantumSpectral.right_root_psd
#print axioms QuantumSpectral.polynomial_absorb
#print axioms QuantumSpectral.polynomial_cuts
#print axioms QuantumSpectral.polynomial_cut
#print axioms QuantumSpectral.polynomial_cut_eventually
