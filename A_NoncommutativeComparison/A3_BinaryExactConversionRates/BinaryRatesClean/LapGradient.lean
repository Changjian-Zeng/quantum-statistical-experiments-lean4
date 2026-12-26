import LapMap

noncomputable section
namespace SphereCalculus
open Matrix MvPolynomial

theorem lap_gradient {D : Type} [Fintype D] {P : Poly D} (p : conjPoly P = P)
    (m : ℕ) (f : Poly D) (z : D → ℂ) :
    (lapMap (exponent P m 1) f - lapMap 0 f) z =
      star ((m : ℂ) • (column (grad P) z)) ⬝ᵥ (column (grad f) z) := by
  change ev z (sphereLap (exponent P m 1) f) - ev z (sphereLap 0 f) = _
  simp only [sphereLap, divTerm, map_sum, ← Finset.sum_sub_distrib, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  have e : ev z (tangL i P) = star (ev z (tang i P)) := by
    have r := congrArg (ev z) (tang_conj i P)
    rw [p, ev_conj] at r
    rw [r, star_star]
  have zero : tangL i (0 : Poly D) = 0 := by simp [tangL, dz, rz]
  change _ = star ((m : ℂ) * ev z (tang i P)) * ev z (tang i f)
  simp only [dualTerm, grad, exponent, tangL_scale, zero, map_sub, map_mul, ev_C,
    e, map_zero, Complex.ofReal_one, star_mul, star_natCast]
  ring

end SphereCalculus

#print axioms SphereCalculus.lap_gradient
