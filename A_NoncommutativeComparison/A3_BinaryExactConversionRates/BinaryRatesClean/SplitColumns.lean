import CenterMass

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I O J D : Type} [Fintype I]
    {M T : Sq I} {X : Sq O} {m : J → ℝ} {S : J → Sq I} {R : D → Matrix I O ℂ}

/-- Resolve each column into its components in the eigenspaces of the central matrix. -/
def splitCol (S : J → Sq I) (R : D → Matrix I O ℂ) (p : J × D) : Matrix I O ℂ :=
  S p.1 * R p.2

variable [Fintype J]

theorem splitCol_norm [DecidableEq I] [DecidableEq O] [Fintype D]
    (s : AtSpectrum M m S) (hs : ∑ j, S j = 1) (hr : ∑ d, (R d)ᴴ * R d = 1) :
    ∑ p, (splitCol S R p)ᴴ * splitCol S R p = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Eq.trans ?_ hr
  apply Finset.sum_congr rfl
  intro d _
  have eq (j : J) : (splitCol S R (j,d))ᴴ * splitCol S R (j,d) =
      (R d)ᴴ * S j * R d := by
    dsimp only [splitCol]
    rw [conjTranspose_mul, (s.herm j).eq, ← Matrix.mul_assoc, Matrix.mul_assoc _ (S j) (S j),
      s.idem]
  simp only [eq, ← Matrix.sum_mul, ← Matrix.mul_sum, hs, Matrix.mul_one]

variable [Fintype O]

theorem splitCol_intertwine (s : AtSpectrum M m S) (ht : ∀ j, T * S j = S j * T)
    (hx : ∀ d, T * R d = M * R d * X) (p : J × D) :
    T * splitCol S R p = (m p.1 : ℂ) • (splitCol S R p * X) := by
  rw [splitCol, ← Matrix.mul_assoc, ht, Matrix.mul_assoc, hx, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, s.eigR, Matrix.smul_mul, Matrix.smul_mul]

theorem splitCol_eigen [DecidableEq I] [DecidableEq O] [Fintype D]
    (s : AtSpectrum M m S) (hs : ∑ j, S j = 1) (hr : ∑ d, (R d)ᴴ * R d = 1)
    (ht : ∀ j, T * S j = S j * T) (hx : ∀ d, T * R d = M * R d * X)
    {v : ℝ} {E : Sq O} (he : E ≠ 0) (hev : X * E = (v : ℂ) • E) :
    ∃ (j : J) (C : Matrix I O ℂ), C ≠ 0 ∧ T * C = ((m j * v : ℝ) : ℂ) • C := by
  have nz : ∃ p, splitCol S R p * E ≠ 0 := by
    by_contra! h
    apply he
    have eq := congrArg (fun A : Sq O => A * E) (splitCol_norm s hs hr)
    simpa only [Matrix.sum_mul, Matrix.mul_assoc, h, Matrix.mul_zero, Finset.sum_const_zero,
      Matrix.one_mul] using eq.symm
  obtain ⟨p,hp⟩ := nz
  refine ⟨p.1, splitCol S R p * E, hp, ?_⟩
  rw [← Matrix.mul_assoc, splitCol_intertwine s ht hx, Matrix.smul_mul, Matrix.mul_assoc,
    hev, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]

end WordFixed
#print axioms WordFixed.splitCol
#print axioms WordFixed.splitCol_norm
#print axioms WordFixed.splitCol_intertwine
#print axioms WordFixed.splitCol_eigen
