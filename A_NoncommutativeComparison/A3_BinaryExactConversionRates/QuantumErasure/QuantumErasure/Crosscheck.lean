import QuantumErasure.Readout
import QuantumErasure.Lift
namespace QuantumErasure
open BlockDiagMemory Matrix
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem liftReadout (W : Matrix ι κ ℂ) (D E F : Matrix κ κ ℂ) (hD : D.PosSemidef)
    (hE : E.PosSemidef) (hF : F.PosSemidef) (hs : D + E + F = Wᴴ * W) :
    ∃ Φ : CPTPMap ι (Fin 3), ∀ X : Matrix κ κ ℂ,
      Φ.apply (W * X * Wᴴ) = diagonal ![(D * X).trace, (E * X).trace, (F * X).trace] := by
  obtain ⟨P,Q,R,hP,hQ,hR,h,t,u,v⟩ := lift_three W D E F hD hE hF hs
  have hp : ∀ k : Fin 3, (![P,Q,R] k).PosSemidef := by
    intro k
    fin_cases k
    · exact hP
    · exact hQ
    · exact hR
  have hm : (∑ k : Fin 3, ![P,Q,R] k) = 1 := by
    simpa [Fin.sum_univ_succ,add_assoc] using h
  obtain ⟨Φ,hΦ⟩ := channel_of_effects _ hp hm
  refine ⟨Φ, fun X => ?_⟩
  have eq (S : Matrix ι ι ℂ) : (S * (W * X * Wᴴ)).trace = (Wᴴ * S * W * X).trace := by
    rw [←Matrix.mul_assoc, Matrix.trace_mul_cycle, ←Matrix.mul_assoc]
  rw [hΦ]
  congr 1
  funext k
  fin_cases k <;> simp [eq,t,u,v]

theorem noMismatch (X : Matrix ι ι ℂ) (x y : Fin 3 → ℂ) (hne : x ≠ y) :
    ¬ ∃ E : Fin 3 → Matrix ι ι ℂ, (∀ k, (E k).PosSemidef) ∧ (∑ k,E k)=1 ∧
      (∀ k, (E k * X).trace = x k) ∧ (∀ k, (E k * X).trace = y k) := by
  rw [← readout_iff]
  rintro ⟨Φ,h,g⟩
  apply hne
  funext k
  rw [← Matrix.diagonal_apply_eq x k, ← Matrix.diagonal_apply_eq y k, ←h, ←g]

example : ∃ Φ : CPTPMap Empty (Fin 3), Φ.apply 0 = diagonal 0 ∧ Φ.apply 0 = diagonal 0 := by
  rw [readout_iff]
  refine ⟨fun _ => 0, fun _ => Matrix.PosSemidef.zero, ?_, ?_, ?_⟩
  · ext i
    exact nomatch i
  · simp
  · simp
end QuantumErasure
