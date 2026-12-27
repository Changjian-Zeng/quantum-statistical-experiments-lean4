import OrbitConversion

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
variable {J : Type} [Fintype J] [DecidableEq J] {A B σ τ : Sq J}

theorem strict_tensor_difference (ha : A.PosSemidef) (hb : B.PosDef) (h : (B-A).PosDef)
    (n : ℕ) : (tensorPowerMat B (n+1) - tensorPowerMat A (n+1)).PosDef := by
  have e (M : Sq J) : tensorPowerMat M 1 =
      M.submatrix (fun x => x 0) (fun x => x 0) := by
    ext i j : 1
    simp [tensorPowerMat_apply]
  have hin : Function.Injective (fun x : Fin 1 → J => x 0) := by
    intro x y p
    funext i
    rw [Subsingleton.elim i 0]
    exact p
  have h1 : (tensorPowerMat B 1 - tensorPowerMat A 1).PosDef := by
    rw [e,e]
    exact h.submatrix hin
  induction n with
  | zero => exact h1
  | succ n ih =>
    let k := n+1
    have p := (tensorPowerMat_posDef hb k).kronecker h1
    have q := ih.posSemidef.kronecker (tensorPowerMat_posSemidef ha 1)
    have u := p.add_posSemidef q
    have l : ((tensorPowerMat B k ⊗ₖ tensorPowerMat B 1) -
        (tensorPowerMat A k ⊗ₖ tensorPowerMat A 1)).PosDef := by
      convert u using 1
      ext i j : 1
      simp only [k,Matrix.add_apply,Matrix.sub_apply,kroneckerMap_apply]
      ring
    rw [tensor_split B (n+1) 1,tensor_split A (n+1) 1]
    exact l.submatrix (splitWord J k 1).injective

def outerLetter (σ τ : Sq J) (u : ℝ) := (1-u) • σ + u • τ

omit [DecidableEq J] in
theorem outer_state (hs : IsQuantumState σ) (ht : IsFaithfulState τ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) : IsFaithfulState (outerLetter σ τ u) := by
  rw [outerLetter,add_comm]
  exact ⟨(ht.1.smul hu.1).add_posSemidef (hs.1.smul (sub_nonneg.mpr hu.2.le)),
    (mixture_state ht.isQuantumState hs hu).2⟩

theorem flag_center_positive (hs : IsQuantumState σ) (ht : IsFaithfulState τ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) {n : ℕ} (hn : 0 < n)
    (hsz : (n:ℝ) * u ≤ 1/2) :
    ((2:ℝ) • tensorPowerMat (outerLetter σ τ u) n - tensorPowerMat σ n).PosDef := by
  have hp : (outerLetter σ τ u - (1-u) • σ).PosDef := by
    rw [outerLetter,add_sub_cancel_left]
    exact ht.1.smul hu.1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have d := strict_tensor_difference (hs.1.smul (sub_nonneg.mpr hu.2.le))
    (outer_state hs ht hu).1 hp k
  rw [RowEmission.power_scale] at d
  have e : 0 ≤ (2:ℝ)*(1-u)^(k+1)-1 := by
    have w := one_add_mul_le_pow (a := -u) (by linarith [hu.2]) (k+1)
    rw [← sub_eq_add_neg] at w
    linarith
  have q := (d.smul (show (0:ℝ) < 2 by norm_num)).add_posSemidef
    ((tensorPowerMat_posSemidef hs.1 (k+1)).smul e)
  convert q using 1
  module

end QuantumCommon
