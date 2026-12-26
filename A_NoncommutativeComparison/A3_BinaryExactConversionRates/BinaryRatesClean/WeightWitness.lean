import CircleData

noncomputable section
namespace CircleLimits
open Matrix QCert JointGrid CongruentForms SingleSign
open scoped MatrixOrder ComplexOrder

variable {L : Type} [Fintype L] {I : Type*} {c : L → ℝ} {p : I → L → ℝ}
    {N : I → ∀ W : Packet L, Sq W.D}

theorem weight_witness (hd : 0 < ∑ i, c i) (atom : Monochrome p N)
    (adj : ∀ W, ∃ C : ℝ, ∀ i, ∃ j, p j = degreePart c ∧
      N i W ≤ Real.exp (C * dist (p i) (degreePart c)) • N j W) :
    ∃ i, p i = degreePart c := by
  have ne : Nonempty L := by
    by_contra! empty
    simp at hd
  obtain ⟨l⟩ := ne
  obtain ⟨i, _, _⟩ := atom l
  obtain ⟨_, step⟩ := adj (Packet.one L)
  obtain ⟨j, eq, _⟩ := step i
  exact ⟨j, eq⟩

theorem monochrome_of_vertices [DecidableEq L]
    (f : ∀ l, ∃ i, p i = Pi.single l (1 : ℝ) ∧ ∀ W, N i W = W.val l) :
    Monochrome p N := by
  intro l
  obtain ⟨i, eq, val⟩ := f l
  refine ⟨i, ?_, val⟩
  intro y
  rw [eq]
  simp [slope, Pi.single_apply, ite_mul]

end CircleLimits
#print axioms CircleLimits.weight_witness
#print axioms CircleLimits.monochrome_of_vertices
