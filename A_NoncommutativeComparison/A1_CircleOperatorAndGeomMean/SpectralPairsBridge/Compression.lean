import WeightedRoots
noncomputable section
namespace SpectralPairs
open Matrix QuantumCommon
open scoped MatrixOrder ComplexOrder
variable {n m d k : ℕ}

def discard (U : Matrix (Fin m) (Fin n) ℂ) (A : Mat m) : Mat n := Uᴴ * A * U

theorem lost_nonneg {U : Matrix (Fin m) (Fin n) ℂ} (hu : Uᴴ * U = 1)
    {A : Mat m} (h : A.PosSemidef) : 0 ≤ A.trace - (discard U A).trace := by
  let P : Mat m := 1 - U * Uᴴ
  have pe : Pᴴ * P = P := by
    unfold P
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.mul_assoc U Uᴴ U, hu, Matrix.mul_one, sub_self, sub_zero]
  have t := (h.mul_mul_conjTranspose_same P).trace_nonneg
  rw [trace_mul_cycle, pe] at t
  unfold P at t
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub] at t
  rwa [discard, trace_mul_cycle]

def retract (U : Matrix (Fin m) (Fin n) ℂ) (hu : Uᴴ * U = 1)
    (B : Mat n) (hb : B.PosSemidef) (ht : B.trace = 1) : PositiveTP (Fin m) (Fin n) where
  act := {
    toFun := fun A => discard U A + (A.trace - (discard U A).trace) • B
    map_add' := by
      intro A C
      simp only [discard, Matrix.mul_add, Matrix.add_mul, trace_add, add_sub_add_comm, add_smul]
      abel
    map_smul' := by
      intro a A
      simp only [discard, Matrix.mul_smul, Matrix.smul_mul, trace_smul, RingHom.id_apply,
        smul_add, ← smul_sub, smul_assoc] }
  positive A h := by
    have p := h.mul_mul_conjTranspose_same Uᴴ
    rw [conjTranspose_conjTranspose] at p
    exact p.add (hb.smul (lost_nonneg hu h))
  trace_eq A := by
    change (discard U A + (A.trace - (discard U A).trace) • B).trace = _
    rw [trace_add, trace_smul, ht, smul_eq_mul, mul_one, add_sub_cancel]

theorem both_support (U : Matrix (Fin m) (Fin n) ℂ) (hu : Uᴴ * U = 1)
    (A B : Mat n) (hb : B.PosSemidef) (ht : B.trace = 1) :
    Both A B (U*A*Uᴴ) (U*B*Uᴴ) := by
  have e (X : Mat n) : (retract U hu B hb ht).act (U*X*Uᴴ) = X := by
    have p : discard U (U*X*Uᴴ) = X := by
      rw [discard, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
        Matrix.mul_assoc, hu, Matrix.mul_one]
    change discard U (U*X*Uᴴ) + ((U*X*Uᴴ).trace - (discard U (U*X*Uᴴ)).trace) • B = X
    rw [p, trace_mul_cycle, hu, Matrix.one_mul, sub_self, zero_smul, add_zero]
  exact ⟨⟨isometryMap U hu, rfl, rfl⟩, ⟨retract U hu B hb ht, e _, e _⟩⟩

structure Support (A B : Mat m) (X : Mat n) (b : Fin n → ℝ) where
  incl : Matrix (Fin m) (Fin n) ℂ
  iso : inclᴴ * incl = 1
  faithful : X.PosDef
  positive : ∀ i, 0 < b i
  normA : X.trace = 1
  normB : (diagReal b).trace = 1
  first : incl * X * inclᴴ = A
  second : incl * diagReal b * inclᴴ = B

theorem Support.both {A B : Mat m} {X : Mat n} {b : Fin n → ℝ} (p : Support A B X b) :
    Both X (diagReal b) A B := by
  have hp : (diagReal b).PosSemidef :=
    PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨(p.positive i).le, rfl⟩)
  simpa only [p.first,p.second] using both_support p.incl p.iso X (diagReal b) hp p.normB

theorem supported_pencil {A B : Mat m} {C D : Mat d} {X Y : Mat n} {b : Fin n → ℝ}
    (p : Support A B X b) (q : Support C D Y b) (hn : n ≤ 3) {N : ℕ}
    (e : Samples X Y (fun i => (b i : ℂ)) N) : Both A B C D :=
  p.both.symm.trans ((small_pencil hn p.faithful.isHermitian q.faithful.isHermitian
    (fun i => Complex.ofReal_ne_zero.mpr (p.positive i).ne') e).trans q.both)

theorem supported_atoms {A B : Mat m} {C D : Mat d} {X : Mat n} {Y : Mat k}
    {b : Fin n → ℝ} {c : Fin k → ℝ} (p : Support A B X b) (q : Support C D Y c)
    (hn : n ≤ 3) {N : ℕ} (e : ∀ j, N ≤ j → j ≤ N+2 → Matched X b Y c j) :
    n = k ∧ Both A B C D := by
  obtain ⟨f,g⟩ := three_samples hn p.faithful.isHermitian q.faithful.isHermitian
    p.positive q.positive e
  exact ⟨f,p.both.symm.trans (g.trans q.both)⟩

end SpectralPairs
