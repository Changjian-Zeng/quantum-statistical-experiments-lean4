import PowerReading

noncomputable section
namespace SingleSign
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

structure CycleState {G : Type} [Group G] (τ : G → ℂ) : Prop where
  one : τ 1 = 1
  positive : ∀ (I : Type) [Fintype I] (g : I → G),
    (Matrix.of fun i j => τ ((g i)⁻¹ * g j)).PosSemidef

variable {G : Type} [Group G] {τ : G → ℂ}

theorem CycleState.bound (h : CycleState τ) (g : G) : ‖τ g‖ ≤ 1 := by
  let v : Fin 2 → G := ![1,g]
  have hp := h.positive (Fin 2) v
  have adj : τ g⁻¹ = star (τ g) := by simpa [v] using (hp.1.apply 1 0).symm
  have det := hp.det_nonneg
  rw [Matrix.det_fin_two] at det
  simp only [Matrix.of_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one, inv_one,
    one_mul, inv_mul_cancel, mul_one, h.one, adj, Complex.star_def, Complex.mul_conj] at det
  have b := (Complex.nonneg_iff.mp det).1
  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at b
  exact le_trans (le_abs_self _) ((sq_le_one_iff_abs_le_one _).mp (sub_nonneg.mp b))

theorem CycleState.of_unitary {H : Type} [Fintype H] [DecidableEq H] (U : G →* Sq H)
    (hu : ∀ g, (U g)ᴴ * U g = 1) {A : Sq H} (ha : A.PosSemidef) (ht : A.trace = 1) :
    CycleState (fun g => (A * U g).trace) := by
  refine ⟨by rw [map_one, Matrix.mul_one, ht], ?_⟩
  intro I _ g
  let B := CFC.sqrt A
  have bh : Bᴴ = B := (CFC.sqrt_nonneg A).posSemidef.1.eq
  have bs : B * B = A := CFC.sqrt_mul_sqrt_self A ha.nonneg
  have inv (x : G) : U x⁻¹ = (U x)ᴴ :=
    (left_inv_eq_right_inv (hu x) (by rw [← map_mul, mul_inv_cancel, map_one])).symm
  let K (k : H) : Matrix H I ℂ := Matrix.of fun a i => (U (g i) * B) a k
  have gram : (Matrix.of fun i j => (A * U ((g i)⁻¹ * g j)).trace) =
      ∑ k, (K k)ᴴ * K k := by
    ext i j : 1
    have e : ((U (g i) * B)ᴴ * (U (g j) * B)).trace =
        (A * U ((g i)⁻¹ * g j)).trace := by
      rw [conjTranspose_mul, bh, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
        ← Matrix.mul_assoc B B, bs, Matrix.mul_assoc, map_mul, inv]
    rw [Matrix.of_apply, ← e, Matrix.sum_apply]
    rfl
  rw [gram]
  exact Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_conjTranspose_mul_self _

end SingleSign
#print axioms SingleSign.CycleState
#print axioms SingleSign.CycleState.bound
#print axioms SingleSign.CycleState.of_unitary
