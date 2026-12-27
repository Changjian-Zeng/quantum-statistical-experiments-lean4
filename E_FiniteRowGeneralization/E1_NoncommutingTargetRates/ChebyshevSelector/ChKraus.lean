import ChKrausPreserve

namespace ChebyshevSelector
open Matrix Finset BlockDiagMemory
variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    {P : Matrix J J ℂ}

open Polynomial

theorem lift_first (hp : P * P = P) (S : Finset D)
    {N : ℕ} (r : Fin (N+1) → Finset D → ℝ) {c : ℝ}
    (hh : ∀ i A, ¬ S ⊆ A → r i A = 0)
    (hf : r 0 S = c) (hg : ∀ i : Fin N, r i.succ S = 0) :
    OccupSum P (r 0) * RestMode P S = Complex.ofReal c • Occup P S ∧
      ∀ i : Fin (N+1), i.val ≠ 0 → OccupSum P (r i) * RestMode P S = 0 := by
  constructor
  · rw [rest_kraus S (occup_q_fix hp S _ (hh 0)).2,occup_sum_mul hp,hf]
  intro i
  refine Fin.cases (by simp) (fun j _ => ?_) i
  rw [rest_kraus S (occup_q_fix hp S _ (hh j.succ)).2,occup_sum_mul hp,hg j,Complex.ofReal_zero,zero_smul]

theorem positive_kraus (hp : P * P = P) (ha : Pᴴ = P)
    (S : Finset D) (z : ℝ[X]) (hz : ∀ t ∈ Set.Icc (S.card:ℝ) (Fintype.card D), 0 ≤ z.eval t) :
    ∃ Φ : CPMap (D → J) (D → J),
      Φ.krausSum = OccupQ P S * aeval (OccupCount D P) z ∧
      (∀ i, Φ.kraus i ∈ OccupSpan D P (S.card + z.natDegree)) ∧
      (∀ i, (Φ.kraus i)ᴴ = Φ.kraus i) ∧
      (∀ i, OccupQ P S * Φ.kraus i = Φ.kraus i ∧ Φ.kraus i * OccupQ P S = Φ.kraus i) ∧
      (∃ h : 0 < Φ.krausLen,
        Φ.kraus ⟨0,h⟩ * RestMode P S =
          Complex.ofReal (Real.sqrt (z.eval (S.card:ℝ))) • Occup P S ∧
        ∀ i : Fin Φ.krausLen, i.val ≠ 0 → Φ.kraus i * RestMode P S = 0) := by
  obtain ⟨N,r,hr,hs,hf,hg,hh⟩ := selected_columns S z hz
  let Φ : CPMap (D → J) (D → J) := ⟨N+1,fun i => OccupSum P (r i)⟩
  refine ⟨Φ,?_,?_,?_,?_,?_⟩
  · exact occup_square_sum hp ha S z r hs
  · exact fun i => (hr i).occup_span hp
  · exact fun i => occup_sum_star ha (r i)
  · exact fun i => occup_q_fix hp S (r i) (hh i)
  exact ⟨Nat.succ_pos N,lift_first hp S r hh hf hg⟩

end ChebyshevSelector
