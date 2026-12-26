import QuantumSpectral.SplitTestEndpoint

/-! The operator norm endpoint can have distinct optimal factors. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {P Y : Space d}


theorem split_gram_norm (Y : Space d) : Y * Yᴴ ≤ (opNorm Y)^2 • (1 : Space d) := by
  by_cases hd : 0 < d
  · let H := isPSD_mul_conjTranspose Y
    let V : Space d := H.1.eigenvectorUnitary
    let x := H.1.eigenvalues
    have hv : V * Vᴴ = 1 := unitary_mul_conjTranspose H.1.eigenvectorUnitary
    have hv' : Vᴴ * V = 1 := unitary_conjTranspose_mul H.1.eigenvectorUnitary
    have diag : Y * Yᴴ = V * diagonal (fun i => (x i : ℂ)) * Vᴴ := isHermitian_spectral_eq H.1
    let c := (opNorm Y)^2
    have top (i) : x i ≤ c := by
      unfold c
      rw [opNorm_sq_eq_of_unitary_diag hd Y hv' hv x H.eigenvalues_nonneg diag]
      exact Finset.le_sup' x (Finset.mem_univ i)
    let R := diagonal (fun i => (c:ℂ) - (x i : ℂ))
    have eq : c • (1 : Space d) - Y * Yᴴ = V * R * Vᴴ := by
      have e : R = c • (1 : Space d) - diagonal (fun i => (x i : ℂ)) := by
        ext i j
        by_cases h : i = j
        · subst j; simp [R,Complex.real_smul]
        · simp [R,h]
      rw [e,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,
        Matrix.smul_mul,hv,← diag]
    rw [Matrix.le_iff,eq]
    exact (PosSemidef.diagonal (fun i => sub_nonneg.mpr
      (Complex.le_def.mpr ⟨top i,rfl⟩)) : R.PosSemidef).mul_mul_conjTranspose_same V
  · have dz := Nat.eq_zero_of_not_pos hd
    subst d
    exact le_of_eq (Subsingleton.elim _ _)

theorem split_fixed_lower (P : Space d) (ph : Pᴴ = P) (pq : P*P = P)
    (tr : P.trace = 1) (eq : P * Y = P) : 1 ≤ opNorm Y := by
  have t := (Matrix.le_iff.mp (split_gram_norm Y)).mul_mul_conjTranspose_same P
  have ey : Yᴴ * P = P := by simpa only [Matrix.conjTranspose_mul,ph] using
    (congrArg Matrix.conjTranspose eq)
  rw [ph,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,pq,
    ← Matrix.mul_assoc P Y,eq,Matrix.mul_assoc P Yᴴ,ey,pq] at t
  have low := (Complex.nonneg_iff.mp t.trace_nonneg).1
  rw [Matrix.trace_sub,Matrix.trace_smul,tr,Complex.sub_re,Complex.smul_re,Complex.one_re,
    smul_eq_mul,mul_one] at low
  exact (sq_le_sq₀ zero_le_one (opNorm_nonneg Y)).mp (by simpa using sub_nonneg.mp low)

theorem split_corner_power (m : ℕ) (s : ℝ) :
    matPosRpow (firstCorner m) s = firstCorner m := by
  have h : (firstCorner m).IsHermitian := (firstCorner_spec m).star
  have l : (1 : Space (m+1))ᴴ * 1 = 1 := by simp
  have r : (1 : Space (m+1)) * (1 : Space (m+1))ᴴ = 1 := by simp
  let x := fun i : Fin (m+1) => if i = 0 then (1:ℝ) else 0
  have e : firstCorner m = 1 * diagonal (fun i => (x i : ℂ)) * (1 : Space (m+1))ᴴ := by
    simp [firstCorner,x]
    intro i
    split <;> simp
  rw [matPosRpow_eq_of_unitary_diag h l r x e]
  simp only [firstCorner,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
  apply congrArg diagonal
  funext i
  by_cases t : i = 0 <;> simp [x,t]

theorem split_endpoint_nonunique :
    ∃ (G : Space 2), G ∈ flatStates 2 ∧ G ≠ 1 ∧
      (∀ s : ℝ, matPosRpow G s * G = G ∧ matPosRpow G s * 1 = G ∧
        ∀ Y : Space 2, matPosRpow G s * Y = G → 1 ≤ opNorm Y) ∧
      opNorm G = 1 ∧ opNorm (1 : Space 2) = 1 := by
  let P := firstCorner 1
  have h := firstCorner_spec 1
  have ph : Pᴴ = P := h.star
  have pq : P*P = P := h.idem
  have pp : P.PosSemidef := by simpa only [ph,pq] using posSemidef_self_mul_conjTranspose P
  have neq : P ≠ 1 := by
    intro e
    have k := congrArg (fun X : Space 2 => X 1 1) e
    norm_num [P,firstCorner] at k
  have up : P ≤ 1 := by
    rw [Matrix.le_iff]
    have a := posSemidef_self_mul_conjTranspose (1-P)
    rw [conjTranspose_sub,conjTranspose_one,ph,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.one_mul,pq,sub_self,sub_zero] at a
    exact a
  refine ⟨P,⟨pp,h.tr⟩,neq,?_,?_,?_⟩
  · intro s
    rw [show matPosRpow P s = P from split_corner_power 1 s]
    exact ⟨pq,Matrix.mul_one _,fun _ e => split_fixed_lower P ph pq h.tr e⟩
  · exact le_antisymm ((moment_op_le P).mpr (by rw [ph,pq];exact up))
      (split_fixed_lower P ph pq h.tr pq)
  · exact le_antisymm ((moment_op_le (1 : Space 2)).mpr (by simp))
      (split_fixed_lower P ph pq h.tr (Matrix.mul_one _))

end QuantumSpectral
