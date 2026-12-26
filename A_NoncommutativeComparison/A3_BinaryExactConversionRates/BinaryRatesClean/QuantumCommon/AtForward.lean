import QuantumCommon.AtForwardEstimate

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2400000

variable {I O H D : Type} [Fintype I] [Fintype O] [Fintype H] [Fintype D]
  [DecidableEq I] [DecidableEq O] [DecidableEq H] [Nonempty O] [Nonempty D]

theorem atForward (Z s : Fin 2 → Sq I) (z : Fin 2 → H → ℂ)
    (e : Fin 2 → D → O → ℂ) (W : Fin 2 → D → Sq I) (Y : Fin 2 → Sq O)
    (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hs : ∀ i, (s i).IsHermitian) (hd : ∀ i, s i * s i = s i)
    (hsZ : ∀ i, s i * Z i = Z i) (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (he : ∀ i g, star (e i g) ⬝ᵥ e i g = 1)
    (hw : ∀ i g, (W i g)ᴴ * W i g ≤ s i)
    (hc : (Fintype.card D:ℂ)⁻¹ • (∑ g, (star (e 0 g) ⬝ᵥ e 1 g) • ((W 0 g)ᴴ * W 1 g)) =
      (star (z 0) ⬝ᵥ z 1) • (s 0 * s 1))
    (ho : ∀ i, (∑ g, ((Fintype.card D:ℂ)⁻¹ * (W i g * Z i * (W i g)ᴴ).trace) •
      vecProj (e i g)) ≤ Y i) :
    Exact (fun i => vecProj (z i) ⊗ₖ Z i) Y := by
  have hk : 0 < (Fintype.card D:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine atForward_estimate Z s z e W Y (fun _ => (Fintype.card D:ℝ)⁻¹)
    (fun _ => (inv_pos.mpr hk).le) ?_ hZ hY hs hd hsZ hz he hw ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk.ne']
  · simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, Finset.smul_sum] using hc
  · simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using ho

/-- The tag overlaps may depend on the angle. Only each actual overlap needs
    to be realizable, even when the common factor exceeds one. -/
theorem atForward_angle (Z s : Fin 2 → Sq I) (z : Fin 2 → H → ℂ)
    (e : Fin 2 → D → O → ℂ) (W : Fin 2 → D → Sq I) (Y : Fin 2 → Sq O)
    (t : ℝ) (c : D → ℝ)
    (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hs : ∀ i, (s i).IsHermitian) (hd : ∀ i, s i * s i = s i)
    (hsZ : ∀ i, s i * Z i = Z i) (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (he : ∀ i g, star (e i g) ⬝ᵥ e i g = 1)
    (hw : ∀ i g, (W i g)ᴴ * W i g ≤ s i)
    (hz01 : star (z 0) ⬝ᵥ z 1 = (t:ℂ))
    (he01 : ∀ g, star (e 0 g) ⬝ᵥ e 1 g = ((t*(Fintype.card D:ℝ)*c g:ℝ):ℂ))
    (hpart : s 0*s 1 = ∑ g, (c g:ℂ) • ((W 0 g)ᴴ * W 1 g))
    (ho : ∀ i, (∑ g, ((Fintype.card D:ℂ)⁻¹ * (W i g * Z i * (W i g)ᴴ).trace) •
      vecProj (e i g)) ≤ Y i) :
    Exact (fun i => vecProj (z i) ⊗ₖ Z i) Y := by
  refine atForward Z s z e W Y hZ hY hs hd hsZ hz he hw ?_ ho
  rw [hz01, hpart, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [he01, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
    smul_smul, smul_smul]
  have hk : (Fintype.card D:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := D)).ne'
  congr 1
  field_simp

end QuantumCommon
