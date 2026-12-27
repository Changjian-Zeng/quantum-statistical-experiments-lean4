import NcDimTape

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory
variable {m g : ℕ} {D I O : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {M ρ : ℝ}

open Real

variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
    {l d : ℕ}

omit [DecidableEq Q] in
theorem register_exp (hd : 0 < d) (hq : Fintype.card Q ≤ d)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/2) (hl : (l:ℝ) ≤ m * ρ) :
    (Fintype.card (Register m l Q) : ℝ) ≤ exp (m * (binEntropy ρ + ρ * log d)) := by
  have hw : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  refine le_trans ?_ (dim_entropy hw hr hr' hl)
  have he : (Fintype.card (Register m l Q):ℝ) ≤
      ↑(∑ j ∈ range (l+1), m.choose j * d^j) := Nat.cast_le.mpr (register_dim_le m l Q hq)
  push_cast at he
  exact he

theorem dim_decode_nu (h : U) (hM : 1 ≤ M) :
    Nu M (SuperMat m (U ⊕ Q) (Register m l Q) Unit
      (TapeUnit (WideDecode Q m l h)).toLinearMap) ≤
      (Fintype.card (Register m l Q):ℝ)^2 *
        (DimSeries m l (DimRate (Fintype.card (U ⊕ Q)) M))^2 := by
  let _ : Nonempty U := ⟨h⟩
  have he := dim_cp_nu hM (TapeUnit (WideDecode Q m l h))
    (dim_decode_degree h) (dim_decode_norm h)
  simpa only [Fintype.card_unit,Nat.cast_one,one_pow,mul_one] using he

theorem dim_decode_exp (h : U) (hM : 1 ≤ M) (hr : 0 ≤ ρ)
    (hr' : ρ ≤ 1/2) (hl : (l:ℝ) ≤ m * ρ) :
    Nu M (SuperMat m (U ⊕ Q) (Register m l Q) Unit
      (TapeUnit (WideDecode Q m l h)).toLinearMap) ≤
    exp (2*m*(binEntropy ρ + ρ * log (Fintype.card (U ⊕ Q)))) *
      exp (2*m*(binEntropy ρ + ρ * log (DimRate (Fintype.card (U ⊕ Q)) M))) := by
  let _ : Nonempty U := ⟨h⟩
  have he := dim_cp_exp hM (TapeUnit (WideDecode Q m l h))
    (dim_decode_degree h) (dim_decode_norm h) hr hr' hl
  simp only [Fintype.card_unit,Nat.cast_one,one_pow,mul_one] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  rw [mul_assoc (2:ℝ),two_mul,exp_add,← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (register_exp Fintype.card_pos (by simp)
    hr hr' hl) _

theorem dim_channel_exp [Nonempty D] (hM : 1 ≤ M) (Φ : CPTPMap (Space m D I) (Space m D O))
    (hd : KrausDegree g Φ.toCPMap) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/2) (hg : (g:ℝ) ≤ m * ρ) :
    Nu M (SuperMat m D I O Φ.toCPMap.toLinearMap) ≤
      (Fintype.card I:ℝ)^2 * (Fintype.card O:ℝ)^2 *
        exp (2*m*(binEntropy ρ + ρ * log (DimRate (Fintype.card D) M))) := by
  refine dim_cp_exp hM Φ.toCPMap hd (fun i => ?_) hr hr' hg
  rw [CPMap.krausSum,Φ.trace_preserving,Matrix.one_apply_eq,Complex.one_re]

theorem dim_channel_log [Nonempty D] [Nonempty I] [Nonempty O] (hM : 1 ≤ M)
    (Φ : CPTPMap (Space m D I) (Space m D O))
    (hd : KrausDegree g Φ.toCPMap) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/2)
    (hg : (g:ℝ) ≤ m * ρ) (hm : 0 < m) :
    log (Nu M (SuperMat m D I O Φ.toCPMap.toLinearMap)) / m ≤
      2 / m * log ((Fintype.card I:ℝ)*Fintype.card O) + 2 * binEntropy ρ +
        2*ρ*log (DimRate (Fintype.card D) M) := by
  refine dim_cp_log hM Φ.toCPMap hd (fun i => ?_) hr hr' hg hm
  rw [CPMap.krausSum,Φ.trace_preserving,Matrix.one_apply_eq,Complex.one_re]

end NoncommutingTargetRates
