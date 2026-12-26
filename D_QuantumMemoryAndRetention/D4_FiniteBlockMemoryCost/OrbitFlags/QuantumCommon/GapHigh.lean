import QuantumCommon.GapSignal

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {q M N p U : ℕ} {μ τ : ℝ}
    {w : J → I → ℝ} {x : I → ℝ}

omit [Fintype J] in
theorem field_residue
    (hq : q = 4*M) (hm : 0 < M) (hμ : 0 ≤ μ)
    {c : ℤ → ℂ} (h0 : c 0 = (μ:ℂ)) (hc : ∀ l, ‖c l‖ ≤ μ)
    (hs : ∀ y, (gapSmooth N p y : ℂ) = ∑ l ∈ gapModes (p*N), c l * gapPhase ((l:ℝ)*y))
    (w : J → I → ℝ) (x : I → ℝ) (τ : ℝ) (j : J) (b : Fin U)
    (r : ℕ) (hr : r = 0 ∨ M ≤ r ∧ r < 3*M) :
    ‖(∑ a : Fin q, (gapField N p q U w x τ j b a : ℂ) * gapPhase (gridArg q a)^r) -
        (μ:ℂ) * ((∑ i,w j i):ℝ) * aliasCoeff q r‖ ≤
      (q:ℝ)*μ*aliasTail (p*N) M τ w x j := by
  rw [field_modes hs]
  let f := fun l : ℤ => c l * gapPhase ((l:ℝ)*gridArg U b) *
      probeChar w x (-(l:ℝ)*τ) j * aliasCoeff q (l + r)
  have hz : f 0 = (μ:ℂ) * ((∑ i,w j i):ℝ) * aliasCoeff q r := by
    simp [f,h0,probeChar,gapPhase]
  have he : (0:ℤ) ∈ gapModes (p*N) := by simp [gapModes]; positivity
  change ‖(∑ l ∈ gapModes (p*N), f l) - _‖ ≤ _
  rw [← hz, show (∑ l ∈ gapModes (p*N), f l) - f 0 =
    ∑ l ∈ (gapModes (p*N)).erase 0, f l from
    (Finset.sum_erase_eq_sub he).symm]
  exact alias_estimate _ hq hm hc hμ τ w x j hr _

omit [Fintype J] in
theorem field_bands
    (hq : q = 4*M) (hm : 0 < M) (hμ : 0 ≤ μ)
    {c : ℤ → ℂ} (h0 : c 0 = (μ:ℂ)) (hc : ∀ l, ‖c l‖ ≤ μ)
    (hs : ∀ y, (gapSmooth N p y : ℂ) = ∑ l ∈ gapModes (p*N), c l * gapPhase ((l:ℝ)*y))
    (w : J → I → ℝ) (x : I → ℝ) (τ : ℝ) (j : J) (b : Fin U) :
    ((q:ℝ)*μ*(∑ i,w j i) ≤ (∑ a, gapField N p q U w x τ j b a) +
      (q:ℝ)*μ*aliasTail (p*N) M τ w x j) ∧
    (∀ r : ℕ, M ≤ r → r < 3*M →
      ‖(∑ a : Fin q, (gapField N p q U w x τ j b a : ℂ) * gapPhase (gridArg q a)^r)‖ ≤ (q:ℝ)*μ*aliasTail (p*N) M τ w x j) := by
  constructor
  · have ht := field_residue hq hm hμ h0 hc hs w x τ j b 0 (Or.inl rfl)
    have hz := (Complex.abs_re_le_norm _).trans ht
    simp only [pow_zero,mul_one,Nat.cast_zero,alias_zero,Complex.sub_re,
      Complex.re_sum,Complex.ofReal_re] at hz
    rw [show (μ:ℂ) * ((∑ i,w j i):ℝ) * (q:ℂ) =
        (((q:ℝ)*μ*(∑ i,w j i):ℝ):ℂ) by push_cast; ring,Complex.ofReal_re] at hz
    linarith [(abs_le.mp hz).1]
  · intro r hl hr
    have ht := field_residue hq hm hμ h0 hc hs w x τ j b r (Or.inr ⟨hl,hr⟩)
    rw [alias_vanish (by omega : (r:ℤ) ≠ 0) (by rw [abs_lt]; omega : |(r:ℤ)| < (q:ℤ)),
      mul_zero, sub_zero] at ht
    exact ht

end QuantumCommon
