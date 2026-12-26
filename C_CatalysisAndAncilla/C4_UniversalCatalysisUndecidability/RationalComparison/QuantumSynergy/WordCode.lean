import MultiHypCatalysis.SixHypUndecidability

/-! Executable rational rotation tables for pairs of signed words.
The first bit chooses the axis. A true second bit means the forward
rotation. The product is evaluated over integers before a single scaling. -/
namespace QuantumSynergy
open MultiHypCatalysis Matrix

private def letterTable (p : Bool × Bool) : Matrix (Fin 3) (Fin 3) ℤ :=
  let A : Matrix (Fin 3) (Fin 3) ℤ :=
    if p.1 then !![3, -4, 0; 4, 3, 0; 0, 0, 5]
    else !![5, 0, 0; 0, 3, -4; 0, 4, 3]
  if p.2 then A else Aᵀ

/-- Store the nine entries before processing the next letter. -/
private def storeTable (A : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  let rows : Vector (Vector ℤ 3) 3 := Vector.ofFn fun i => Vector.ofFn (A i)
  Matrix.of fun i j => (rows.get i).get j

private def stepTable (A : Matrix (Fin 3) (Fin 3) ℤ) (p : Bool × Bool) :=
  storeTable (A * letterTable p)

private def wordTable (u : List (Bool × Bool)) : Matrix (Fin 3) (Fin 3) ℚ :=
  ((5 : ℚ) ^ u.length)⁻¹ • (u.foldl stepTable 1).map (Int.cast : ℤ → ℚ)

/-- A six-dimensional block diagonal matrix with rational entries. -/
def wordCode (u v : List (Bool × Bool)) : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (wordTable u) 0 0 (wordTable v))

private theorem step_eq (A : Matrix (Fin 3) (Fin 3) ℤ) (p : Bool × Bool) :
    stepTable A p = A * intGenMat p := by
  have eq : letterTable p = intGenMat p := by
    rcases p with ⟨x,y⟩
    cases x <;> cases y <;> rfl
  rw [stepTable, eq]
  ext i j
  simp [storeTable, Vector.get]
  rfl

private theorem fold_eq (u : List (Bool × Bool)) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    u.foldl stepTable A = A * (u.map intGenMat).prod := by
  induction u generalizing A with
  | nil => simp
  | cons p u ih =>
    rw [List.foldl_cons, ih, step_eq, Matrix.mul_assoc, List.map_cons, List.prod_cons]

private theorem table_eval (u : List (Bool × Bool)) :
    wordTable u = (f2ToSO3 (FreeGroup.mk u)).mat := by
  rw [wordTable, fold_eq, Matrix.one_mul, ← five_pow_smul_f2ToSO3_mk,
    inv_smul_smul₀ (by positivity)]

theorem word_eval (u v : List (Bool × Bool)) :
    wordCode u v = (f2ProdToSO6 (FreeGroup.mk u, FreeGroup.mk v)).mat := by
  rw [wordCode, table_eval, table_eval]
  rfl

end QuantumSynergy
