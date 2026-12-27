import NobDegBase

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D G : Type} [Fintype D] [DecidableEq D] [AddCommGroup G] [Fintype G]

theorem character_orthogonality (a b : AddChar G ℂ) [Decidable (a=b)] :
    (∑ x, star (a x) * b x) = if a = b then (Fintype.card G:ℂ) else 0 := by
  classical
  have hd (x : G) : star (a x) * b x = (a⁻¹ * b) x := by
    rw [_root_.mul_apply,AddChar.inv_apply,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
    rfl
  simp_rw [hd]
  rw [AddChar.sum_eq_ite]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left (show a⁻¹ * a = 0 from inv_mul_cancel a),ite_eq_left rfl]
  have hn : a⁻¹ * b ≠ 1 := by rwa [Ne,inv_mul_eq_one]
  have hz : a⁻¹ * b ≠ 0 := hn
  simp [h,hz]

theorem shift_unitaries [DecidableEq G] [DecidableEq (AddChar G ℂ)] (e : D ≃ G) :
    ∃ U : G × AddChar G ℂ → Sq D, U (0,0) = 1 ∧
      (∀ t, (U t)ᴴ * U t = 1) ∧
      (∀ t r, ((U t)ᴴ * U r).trace = if t = r then (Fintype.card D:ℂ) else 0) := by
  classical
  let U (t : G × AddChar G ℂ) : Sq D :=
    Matrix.of fun x y => if e x = e y + t.1 then t.2 (e y) else 0
  have he (t r : G × AddChar G ℂ) (x y : D) :
      ((U t)ᴴ * U r) x y = if e x + t.1 = e y + r.1 then star (t.2 (e x)) * r.2 (e y) else 0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (e.symm (e x + t.1))]
    · simp [U,mul_ite]
    · intro z _ hz
      have hne : e z ≠ e x + t.1 := fun h => hz (e.symm_apply_eq.mpr h.symm).symm
      simp [U,hne]
    simp
  refine ⟨U,?_,?_,?_⟩
  · ext x y; simp [U,Matrix.one_apply]
  · intro t
    ext x y
    rw [he,Matrix.one_apply]
    by_cases h : x = y
    · subst y
      have hn : t.2 (e x) ≠ 0 := by
        intro h
        have hh := t.2.norm_apply (e x)
        simp [h] at hh
      simp [RCLike.star_def,← AddChar.inv_apply_eq_conj,hn]
    simp [h]
  rintro ⟨s,a⟩ ⟨t,b⟩
  simp only [Matrix.trace,Matrix.diag,he,add_right_inj,Prod.mk.injEq]
  by_cases h : s = t
  · simp only [h,ite_true,true_and]
    rw [Fintype.card_congr e,← character_orthogonality a b]
    exact e.sum_comp (fun x => star (a x) * b x)
  simp [h]

theorem normalized_unitaries (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    ∃ (U : D × D → Sq D) (o : D × D), U o = 1 ∧
      (∀ t, (U t)ᴴ * U t = 1) ∧
      (∀ t r, ((U t)ᴴ * U r).trace = if t = r then (Fintype.card D:ℂ) else 0) := by
  classical
  let G := ZMod (Fintype.card D)
  let e : D ≃ G := Fintype.equivOfCardEq (ZMod.card _).symm
  let k : (D × D) ≃ G × AddChar G ℂ := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_prod,AddChar.card_eq,← Fintype.card_congr e])
  obtain ⟨U,hE,hU,hTr⟩ := shift_unitaries e
  refine ⟨U ∘ k,k.symm (0,0),by simp [hE],fun t => hU _,?_⟩
  intro t r
  simp [hTr]

end NonorthogonalBalancing
