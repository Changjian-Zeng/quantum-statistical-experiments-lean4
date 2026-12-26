import QuantumSynergy.FrameData
import Mathlib.NumberTheory.SumFourSquares
namespace QuantumSynergy

theorem rat_square_vector (a : ℂ) (ha : 0 < a.re) (hr : ∃ q : ℚ, (q : ℂ) = a) :
    ∃ v : Fin 4 → ℂ, (∀ i, ∃ q : ℚ, (q : ℂ) = v i) ∧ (∑ i, star (v i) * v i) = a := by
  obtain ⟨q, rfl⟩ := hr
  have hq : (0:ℚ) < q := by simpa using ha
  have hn := Rat.num_nonneg.mpr hq.le
  obtain ⟨a,b,c,d,e⟩ := Nat.sum_four_squares (q.num.natAbs * q.den)
  let u : Fin 4 → ℚ := ![a,b,c,d]
  have den : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have eq : ∑ i, (u i / q.den) * (u i / q.den) = q := by
    have aux : (a:ℚ)^2 + (b:ℚ)^2 + (c:ℚ)^2 + (d:ℚ)^2 =
        (q.num.natAbs:ℚ) * q.den := by exact_mod_cast e
    have he := congrArg (fun z : ℤ => (z:ℚ)) (Int.natAbs_of_nonneg hn)
    rw [Int.cast_natCast] at he
    rw [he] at aux
    have mul : (q.num : ℚ) = q * q.den := (div_eq_iff den).mp (Rat.num_div_den q)
    rw [mul] at aux
    simp [u, Fin.sum_univ_succ]
    field_simp
    nlinarith
  refine ⟨fun i => ((u i / q.den : ℚ) : ℂ), fun i => ⟨_,rfl⟩, ?_⟩
  simpa using congrArg (fun r : ℚ => (r:ℂ)) eq

end QuantumSynergy
