import QuantumCommon.WindowLossScale

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

def windowLossBound (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n m k : ℕ}, m ≤ n → 1 ≤ k →
    ∀ ε : Bool → ℝ, (∀ i, ε i ≤ exp (-(n:ℝ)*arcRadius X Y)) →
    spinOriginal X Y hx hy n m k ε →
      let d := (n:ℝ)-m
      let K := (k:ℝ)/C
      (n:ℝ) ≤ max (K^2*(1+d)) (K*(1+d)^3)

variable {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    {hx : IsQuantumState X} {hy : IsQuantumState Y}

theorem window_loss_bound_iff :
    arcBound X Y hx hy ↔ windowLossBound X Y hx hy := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro n m k hmn hk ε he hs
    have h₀ : ∀ i, 0 ≤ ε i := by
      obtain ⟨K,_,h₁,h₂⟩ := hs
      rintro (_|_)
      · exact le_trans (by positivity) h₁
      · exact le_trans (by positivity) h₂
    have hd := sub_nonneg.mpr (Nat.cast_le.mpr hmn : (m:ℝ) ≤ n)
    exact (window_loss_iff hC (Nat.cast_nonneg k) hd).mp
      (h n m k _ hmn (by ring) hk ε h₀ he hs)
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro n m k d hmn he hk ε _ he' hs
    rw [show d = (n:ℝ)-m by linarith]
    have hd := sub_nonneg.mpr (Nat.cast_le.mpr hmn : (m:ℝ) ≤ n)
    exact (window_loss_iff hC (Nat.cast_nonneg k) hd).mpr (h hmn hk ε he' hs)

theorem window_loss_finite (h : arcBound X Y hx hy) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m k : ℕ}, m ≤ n → 1 ≤ k →
    ∀ ε : Bool → ℝ, (∀ i, ε i ≤ exp (-(n:ℝ)*arcRadius X Y)) →
    spinOriginal X Y hx hy n m k ε →
      let d := (n:ℝ)-m
      let K := (k:ℝ)/C
      ((n:ℝ)^2 ≤ K^5 → (n:ℝ) ≤ K^2*(1+d)) ∧
      (K^5 ≤ (n:ℝ)^2 → (n:ℝ) ≤ K*(1+d)^3) ∧
      (K^5 ≤ (n:ℝ)^2 → 8*K ≤ n → (n:ℝ) ≤ 8*K*d^3) := by
  obtain ⟨C,hC,h⟩ := window_loss_bound_iff.mp h
  refine ⟨C,hC,?_⟩
  intro n m k hmn hk ε he hs d K
  have hk' : 0 < k := hk
  have hK : 0 < K := by unfold K; positivity
  have hd : 0 ≤ d := sub_nonneg.mpr (Nat.cast_le.mpr hmn)
  have hb := h hmn hk ε he hs
  exact ⟨fun hn => window_loss_linear hK hd hn hb,
    fun hn => window_loss_cubic hK hd (Nat.cast_nonneg n) hn hb,
    fun hn hbig => window_loss_cubic_strict hK hd hbig
      (window_loss_cubic hK hd (Nat.cast_nonneg n) hn hb)⟩

end QuantumCommon
