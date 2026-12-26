import EdgeTransport

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory Filter RegularBridge Real Topology
open scoped MatrixOrder ComplexOrder
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

omit [DecidableEq G] in
theorem edge_close {A B : Sq G} (ha : A.PosSemidef) (hb : B.PosSemidef) {c L : ℝ}
    (p : ∀ d : ℝ, L < d → A ≤ exp (c+d) • B) :
    A ≤ exp (c + L) • B := by
  apply read_le ha.isHermitian (hb.smul (exp_pos _).le).isHermitian
  intro x
  have lim : Tendsto (fun d : ℝ => exp (c+d) * (star x ⬝ᵥ B *ᵥ x).re)
      (𝓝[>] L) (𝓝 (exp (c+L) * (star x ⬝ᵥ B *ᵥ x).re)) :=
    ((continuous_const.add continuous_id).rexp.mul continuous_const).continuousWithinAt
  simp only [smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with d hd
  have a := (Complex.nonneg_iff.mp
    ((Matrix.le_iff.mp (p d hd)).dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re] at a
  simpa only [smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]
    using sub_nonneg.mp a

theorem edge_limit (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (t : LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin)
    {c : ℝ} (h : Z 1 ≤ exp c • Z 0) :
    Y 1 ≤ exp (c + fcLimit Z Y {1}) • Y 0 :=
  edge_close (hy 1).1 (hy 0).1 (fun _ lt => edge_above hz hy t h lt)

end AnchorLift
#print axioms AnchorLift.edge_close
#print axioms AnchorLift.edge_limit
