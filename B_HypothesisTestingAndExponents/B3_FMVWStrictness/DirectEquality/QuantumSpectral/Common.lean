import QuantumSpectral.Whole

/-! A common projection family for any finite collection of commuting
positive semidefinite matrices. Refinements may contain zero projections. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {N : ℕ} {I : Type}

private theorem commutant_closed (Y : I → Mat (Fin N)) (herm : ∀ i, (Y i)ᴴ = Y i) :
    IsUnitalStarSubalg {A | ∀ i, A * Y i = Y i * A} where
  zero_mem := by intro i; simp
  one_mem := by intro i; simp
  add_mem := by
    intro A B ha hb i
    rw [Matrix.add_mul, Matrix.mul_add, ha i, hb i]
  sub_mem := by
    intro A B ha hb i
    rw [Matrix.sub_mul, Matrix.mul_sub, ha i, hb i]
  smul_mem := by
    intro c A ha i
    rw [Matrix.smul_mul, Matrix.mul_smul, ha i]
  mul_mem := by
    intro A B ha hb i
    rw [Matrix.mul_assoc, hb i, ← Matrix.mul_assoc, ha i, Matrix.mul_assoc]
  star_mem := by
    intro A ha i
    simpa only [conjTranspose_mul, herm i] using (congrArg conjTranspose (ha i)).symm

private theorem common_new {k : ℕ} (X : I → Mat (Fin N))
    (hx : ∀ i, (X i).PosSemidef) (comm : ∀ i j, X i * X j = X j * X i)
    (P : Fin k → Mat (Fin N)) (hp : ∀ t, Proj (P t))
    (px : ∀ t i, P t * X i = X i * P t) (i : I) :
    ∃ (m : ℕ) (b : Fin m → ℝ) (Q : Fin m → Mat (Fin N)),
      (∀ u, 0 ≤ b u) ∧ (∀ u, Proj (Q u)) ∧
      (∀ u v, u ≠ v → Q u * Q v = 0) ∧ (∑ u, Q u) = 1 ∧
      (∀ u j, Q u * X j = X j * Q u) ∧ (∀ u t, Q u * P t = P t * Q u) ∧
      X i = synth b Q := by
  let Y : I ⊕ Fin k → Mat (Fin N) := Sum.elim X P
  have herm : ∀ j, (Y j)ᴴ = Y j := by
    rintro (j | t)
    · exact (hx j).isHermitian.eq
    · exact (hp t).1
  have mem : ∀ j, X i * Y j = Y j * X i := by
    rintro (j | t)
    · exact comm i j
    · exact (px t i).symm
  obtain ⟨m, b, Q, _, hb, hq, _, oq, eq, sub, tot, _⟩ :=
    whole_complete (hx i) (commutant_closed Y herm) mem
  exact ⟨m, b, Q, hb, hq, oq, tot, fun u j => sub u (.inl j), fun u t => sub u (.inr t), eq⟩

private theorem common_refine {k m : ℕ}
    (P : Fin k → Mat (Fin N)) (Q : Fin m → Mat (Fin N))
    (hp : ∀ t, Proj (P t)) (hq : ∀ u, Proj (Q u))
    (op : ∀ t v, t ≠ v → P t * P v = 0) (oq : ∀ u v, u ≠ v → Q u * Q v = 0)
    (qp : ∀ u t, Q u * P t = P t * Q u) :
    let R := fun z : Fin k × Fin m => P z.1 * Q z.2
    (∀ z, Proj (R z)) ∧ (∀ z w, z ≠ w → R z * R w = 0) := by
  intro R
  have factor (z w : Fin k × Fin m) :
      R z * R w = P z.1 * P w.1 * (Q z.2 * Q w.2) := by
    simp only [R, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q z.2), qp, Matrix.mul_assoc]
  constructor
  · intro z
    refine ⟨?_, ?_⟩
    · exact (conjTranspose_mul _ _).trans (by rw [(hp z.1).1, (hq z.2).1, qp])
    · rw [factor, (hp z.1).2, (hq z.2).2]
  · intro z w ne
    rw [factor]
    by_cases h : z.1 = w.1
    · rw [oq _ _ (fun he => ne (Prod.ext h he)), Matrix.mul_zero]
    · rw [op _ _ h, Matrix.zero_mul]

private theorem common_partial (X : I → Mat (Fin N))
    (hx : ∀ i, (X i).PosSemidef) (comm : ∀ i j, X i * X j = X j * X i) (U : Finset I) :
    ∃ (k : ℕ) (a : I → Fin k → ℝ) (P : Fin k → Mat (Fin N)),
      (∀ i t, 0 ≤ a i t) ∧ (∀ t, Proj (P t)) ∧
      (∀ t u, t ≠ u → P t * P u = 0) ∧ (∑ t, P t) = 1 ∧
      (∀ t i, P t * X i = X i * P t) ∧ (∀ i ∈ U, X i = synth (a i) P) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨1, fun _ _ => 0, fun _ => 1, fun _ _ => le_rfl, fun _ => ?_,
      fun t u ne => (ne (Subsingleton.elim t u)).elim, ?_, ?_, ?_⟩
    · simp [Proj]
    · simp
    · simp
    · simp
  | @insert i U _ ih =>
    obtain ⟨k, a, P, ha, hp, op, tp, px, old⟩ := ih
    obtain ⟨m, b, Q, hb, hq, oq, tq, qx, qp, eq⟩ := common_new X hx comm P hp px i
    let R := fun z : Fin k × Fin m => P z.1 * Q z.2
    let c := fun (j : I) (z : Fin k × Fin m) => if j = i then b z.2 else a j z.1
    let e : Fin (k*m) ≃ Fin k × Fin m := finProdFinEquiv.symm
    obtain ⟨pr, ort⟩ := common_refine P Q hp hq op oq qp
    refine ⟨k*m, fun j t => c j (e t), fun t => R (e t), ?_, fun t => pr (e t),
      fun t u ne => ort _ _ (fun h => ne (e.injective h)), ?_, ?_, ?_⟩
    · intro j t
      dsimp only [c]
      split
      · exact hb _
      · exact ha _ _
    · rw [e.sum_comp R, Fintype.sum_prod_type]
      simp only [R, ← Matrix.mul_sum, tq, Matrix.mul_one, tp]
    · intro t j
      unfold R
      rw [Matrix.mul_assoc, qx, ← Matrix.mul_assoc, px, Matrix.mul_assoc]
    · intro j hj
      have reindex := e.sum_comp (fun z => (c j z : ℂ) • R z)
      rw [synth, reindex, Fintype.sum_prod_type]
      by_cases h : j = i
      · subst j
        rw [Finset.sum_comm, eq]
        simp only [synth, c, ↓reduceIte, R, ← Finset.smul_sum, ← Matrix.sum_mul, tp, Matrix.one_mul]
      · rw [old j ((Finset.mem_insert.mp hj).resolve_left h)]
        simp only [synth, c, h, ↓reduceIte, R, ← Finset.smul_sum, ← Matrix.mul_sum, tq, Matrix.mul_one]

theorem common_pieces {N : ℕ} {I : Type} [Fintype I] (X : I → Mat (Fin N))
    (hx : ∀ i, (X i).PosSemidef) (comm : ∀ i j, X i * X j = X j * X i) :
    ∃ (k : ℕ) (a : I → Fin k → ℝ) (P : Fin k → Mat (Fin N)),
      (∀ i t, 0 ≤ a i t) ∧ (∀ t, Proj (P t)) ∧
      (∀ t u, t ≠ u → P t * P u = 0) ∧ (∀ i, X i = synth (a i) P) := by
  obtain ⟨k, a, P, ha, hp, op, _, _, eq⟩ := common_partial X hx comm Finset.univ
  exact ⟨k, a, P, ha, hp, op, fun i => eq i (Finset.mem_univ i)⟩

end QuantumSpectral
