import BlockDiagMemory.Basic

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι α ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype ο] [DecidableEq ο]

/-- A finite experiment has one output for each unknown hypothesis. -/
def Exact (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) : Prop :=
  ∃ Φ : CPTPMap ι ο, ∀ i, Φ.apply (X i) = Y i

/-- The same finite Kraus representation must serve every hypothesis. -/
def RankExact (k : ℕ) (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) : Prop :=
  ∃ Φ : CPTPMap ι ο, (∀ t, (Φ.kraus t).rank ≤ k) ∧ ∀ i, Φ.apply (X i) = Y i

/-- Physical preparations can be represented on different column spaces. -/
def assemble {δ : τ → Type} (A : (i : τ) → Matrix ι (δ i) ℂ) :
    Matrix ι (Σ i, δ i) ℂ := Matrix.of fun x j => A j.1 x j.2

def columns {δ : τ → Type} (V : Matrix ο (Σ i, δ i) ℂ) (i : τ) :
    Matrix ο (δ i) ℂ := V.submatrix id (Sigma.mk i)

def insertCol {δ : τ → Type} [DecidableEq (Σ i, δ i)] (i : τ) :
    Matrix (Σ i, δ i) (δ i) ℂ := (1 : Matrix (Σ i, δ i) (Σ i, δ i) ℂ).submatrix id (Sigma.mk i)

def mask {δ : τ → Type} [∀ i, Fintype (δ i)] [DecidableEq (Σ i, δ i)] (i : τ) :
    Matrix (Σ i, δ i) (Σ i, δ i) ℂ :=
  insertCol (δ := δ) i * (insertCol (δ := δ) i)ᴴ

omit [Fintype ο] [DecidableEq ο] in
theorem times_insert {δ : τ → Type} [Fintype (Σ i, δ i)] [DecidableEq (Σ i, δ i)]
    (B : Matrix ο (Σ i, δ i) ℂ) (i : τ) :
    B * insertCol (δ := δ) i = columns B i := by
  simpa [insertCol, columns] using
    (Matrix.submatrix_mul B (1 : Matrix (Σ i, δ i) (Σ i, δ i) ℂ) id id (Sigma.mk i) Function.bijective_id).symm

omit [Fintype ο] [DecidableEq ο] in
theorem restrict_mask {δ : τ → Type} [Fintype τ] [∀ i, Fintype (δ i)] [DecidableEq (Σ i, δ i)]
    (B : Matrix ο (Σ i, δ i) ℂ) (i : τ) :
    B * mask (δ := δ) i * Bᴴ = columns B i * (columns B i)ᴴ := by
  rw [mask, ← Matrix.mul_assoc, Matrix.mul_assoc, ← conjTranspose_mul, times_insert]

omit [Fintype ι] [DecidableEq ι] in
theorem restrict_assemble {δ : τ → Type} [Fintype τ] [∀ i, Fintype (δ i)]
    [DecidableEq (Σ i, δ i)] (A : (i : τ) → Matrix ι (δ i) ℂ) (i : τ) :
    assemble A * mask (δ := δ) i * (assemble A)ᴴ = A i * (A i)ᴴ :=
  restrict_mask (assemble A) i

theorem unrestricted_iff (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) :
    Exact X Y ↔ RankExact (Fintype.card ο) X Y := by
  constructor
  · rintro ⟨Φ,h⟩
    exact ⟨Φ,fun t => rank_le_card_height _,h⟩
  · rintro ⟨Φ,_,h⟩
    exact ⟨Φ,h⟩

omit [Fintype α] [DecidableEq α] in
theorem kraus_gram (Φ : CPTPMap ι ο) (A : Matrix ι α ℂ) :
    ∑ t, (Φ.kraus t * A)ᴴ * (Φ.kraus t * A) = Aᴴ * A := by
  simp only [Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
  rw [← Matrix.sum_mul]
  simp only [Matrix.mul_assoc Aᴴ, ← Matrix.mul_sum, Φ.trace_preserving, Matrix.mul_one]

omit [DecidableEq α] in
theorem kraus_outputs (Φ : CPTPMap ι ο) (A : Matrix ι α ℂ) (T : Matrix α α ℂ) :
    Φ.apply (A * T * Aᴴ) =
      ∑ t, (Φ.kraus t * A) * T * (Φ.kraus t * A)ᴴ := by
  simp only [CPTPMap.apply, CPMap.apply, conjTranspose_mul, Matrix.mul_assoc]

end QuantumCommon
