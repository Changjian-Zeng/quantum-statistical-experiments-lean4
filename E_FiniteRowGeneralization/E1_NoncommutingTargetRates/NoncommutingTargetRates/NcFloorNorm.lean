import NcFloorPower

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R] {m : ℕ}

theorem floor_norm_iff (P : Sq D) (hp : P.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ‖P‖ ≤ t ↔ P ≤ t • (1:Sq D) := by
  rw [CStarAlgebra.norm_le_iff_le_algebraMap P ht hp.nonneg,Algebra.algebraMap_eq_smul_one]

theorem floor_order_norm (M : Sq D) {t : ℝ} (ht : 0 ≤ t) :
    ‖M‖ ≤ t ↔ Mᴴ * M ≤ t^2 • (1:Sq D) := by
  rw [← floor_norm_iff _ (posSemidef_conjTranspose_mul_self M) (sq_nonneg t),
    l2_opNorm_conjTranspose_mul_self,← sq]
  exact (sq_le_sq₀ (norm_nonneg _) ht).symm

theorem floor_tensor_norm (A : Fin m → Sq D) (B : Sq R) (f : Fin m → ℝ) {t : ℝ}
    (ha : ∀ i, ‖A i‖ ≤ f i) (hb : ‖B‖ ≤ t) :
    ‖FloorTensor A B‖ ≤ t * ∏ i, f i := by
  have ht := (norm_nonneg _).trans hb
  have hf i := (norm_nonneg _).trans (ha i)
  rw [floor_order_norm _ (mul_nonneg ht (prod_nonneg fun i _ => hf i)),floor_tensor_star,
    floor_tensor_mul,mul_pow,← Finset.prod_pow]
  have h := floor_tensor_scale (fun _ : Fin m => (1:Sq D)) (1:Sq R) (fun i => f i ^ 2) (t^2)
  rw [floor_tensor_one] at h
  rw [← h]
  exact floor_tensor_mono (fun i => posSemidef_conjTranspose_mul_self (A i))
    (posSemidef_conjTranspose_mul_self B) (fun i => (floor_order_norm _ (hf i)).mp (ha i))
    ((floor_order_norm B ht).mp hb)

omit [DecidableEq D] in
theorem floor_sandwich_le {A B : Sq D} (h : A ≤ B) (W : Sq D) :
    W*A*Wᴴ ≤ W*B*Wᴴ := by
  have hp := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).mul_mul_conjTranspose_same W
  rw [Matrix.mul_sub,Matrix.sub_mul] at hp
  exact sub_nonneg.mp hp.nonneg

theorem floor_order_convert {A B : Sq D} {t : ℝ} (ht : 0 < t) (h : t • A ≤ B) :
    A ≤ t⁻¹ • B := by
  have he := smul_le_smul_of_nonneg_left h (inv_pos.mpr ht).le
  rwa [inv_smul_smul₀ ht.ne'] at he

end NoncommutingTargetRates
