import QuantumCommon.PositiveOrder

noncomputable section
namespace SpectralPairs
open Matrix QuantumCommon
open scoped MatrixOrder ComplexOrder

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n m k : ℕ}

def Both (A B : Mat n) (C D : Mat m) : Prop :=
  (∃ P : PositiveTP (Fin n) (Fin m), P.act A = C ∧ P.act B = D) ∧
  (∃ P : PositiveTP (Fin m) (Fin n), P.act C = A ∧ P.act D = B)

variable {A B : Mat n} {C D : Mat m} {E F : Mat k}

theorem Both.symm (h : Both A B C D) : Both C D A B := ⟨h.2, h.1⟩

theorem Both.trans (h : Both A B C D) (g : Both C D E F) : Both A B E F := by
  obtain ⟨⟨P, p, q⟩, ⟨R, r, s⟩⟩ := h
  obtain ⟨⟨Q, a, b⟩, ⟨S, c, d⟩⟩ := g
  exact ⟨⟨⟨Q.act.comp P.act, fun X hx => Q.positive _ (P.positive X hx),
    fun X => (Q.trace_eq _).trans (P.trace_eq X)⟩,
    (congrArg Q.act p).trans a, (congrArg Q.act q).trans b⟩,
    ⟨⟨R.act.comp S.act, fun X hx => R.positive _ (S.positive X hx),
    fun X => (R.trace_eq _).trans (S.trace_eq X)⟩,
    (congrArg R.act c).trans r, (congrArg R.act d).trans s⟩⟩

def transposeMap (n : ℕ) : PositiveTP (Fin n) (Fin n) where
  act := { toFun := Matrix.transpose
           map_add' := transpose_add
           map_smul' := fun _ _ => rfl }
  positive _ h := h.transpose
  trace_eq _ := trace_transpose _

theorem both_transpose (A B : Mat n) : Both A B Aᵀ Bᵀ :=
  ⟨⟨transposeMap n, rfl, rfl⟩, ⟨transposeMap n, transpose_transpose _, transpose_transpose _⟩⟩

def isometryMap (U : Matrix (Fin m) (Fin n) ℂ) (h : Uᴴ * U = 1) :
    PositiveTP (Fin n) (Fin m) where
  act := { toFun := fun X => U * X * Uᴴ
           map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
           map_smul' := by intros; simp [Matrix.mul_smul, Matrix.smul_mul] }
  positive _ hx := hx.mul_mul_conjTranspose_same U
  trace_eq X := by change (U * X * Uᴴ).trace = _; rw [trace_mul_cycle, h, Matrix.one_mul]

theorem both_unitary (U : Mat n) (h : Uᴴ * U = 1)
    {G H : Mat n} (ha : U * A * Uᴴ = G) (hb : U * B * Uᴴ = H) : Both A B G H := by
  have hr := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp h
  have back (X : Mat n) : Uᴴ * (U * X * Uᴴ) * Uᴴᴴ = X := by
    rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      h, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]
  subst G H
  exact ⟨⟨isometryMap U h, rfl, rfl⟩, ⟨isometryMap Uᴴ (by rw [conjTranspose_conjTranspose, hr]),
    back _, back _⟩⟩

def Phase (z : ℂ) : Prop := z * star z = 1

theorem Phase.flip {z : ℂ} (h : Phase z) : star z * z = 1 := (mul_comm _ _).trans h

theorem Phase.mul {z w : ℂ} (h : Phase z) (g : Phase w) : Phase (z*w) := by
  unfold Phase at *
  rw [star_mul, ← mul_assoc, mul_assoc z, g, mul_one, h]

theorem Phase.starred {z : ℂ} (h : Phase z) : Phase (star z) := by
  unfold Phase
  rw [star_star, h.flip]

theorem phase_one : Phase 1 := by simp [Phase]

theorem both_phases (A : Mat n) (b u : Fin n → ℂ) (hu : ∀ i, Phase (u i))
    {G : Mat n} (he : ∀ i j, u i * A i j * star (u j) = G i j) :
    Both A (diagonal b) G (diagonal b) := by
  apply both_unitary (diagonal u)
  · rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    exact (congrArg diagonal (funext fun i => (hu i).flip)).trans diagonal_one
  · ext i j
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    exact he i j
  · rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    change u i * b i * star (u i) = b i
    rw [mul_comm (u i), mul_assoc, show u i * star (u i) = 1 from hu i, mul_one]

end SpectralPairs
