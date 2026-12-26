import GramProfile
import SignedControl

noncomputable section
namespace RayForms
open JointGrid Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {L J : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X : Packet L}
    {T B : Sq X.D} {x ε d : ℝ}

theorem profile_point (hp : ∀ z ∈ Set.Ioo (-1:ℝ) 1, (T + z • B).PosDef)
    (hx : 0 < x) (xl : x < 1) (base : envelope c g X T ≤ ε * profile c g X T B x)
    (u : J → ℝ) (hu : ∀ i, 0 < u i)
    (test : ∀ i, x / u i < 1 ∧ profile c g X T B (x / u i) ≤
      (u i ^ (-d) + ε) * profile c g X T B x) :
    ∃ B' : Sq X.D, T.PosSemidef ∧ (T + B').PosDef ∧
      envelope c g X T ≤ ε * envelope c g X (T + B') ∧
      ∀ i, ∀ s : ℝ, (s = 1 ∨ s = -1) →
        (T + (s / u i) • B').PosSemidef ∧ envelope c g X (T + (s / u i) • B') ≤
          (u i ^ (-d) + ε) * envelope c g X (T + B') := by
  obtain ⟨z,hz,eq⟩ : ∃ z : ℝ, (z = x ∨ z = -x) ∧
      profile c g X T B x = envelope c g X (T + z • B) := by
    rcases le_total (envelope c g X (T + x • B)) (envelope c g X (T + (-x) • B)) with h|h
    · exact ⟨-x,Or.inr rfl,max_eq_right h⟩
    · exact ⟨x,Or.inl rfl,max_eq_left h⟩
  have p : T.PosSemidef := by
    simpa using (hp 0 ⟨neg_one_lt_zero,one_pos⟩).posSemidef
  have q : z ∈ Set.Ioo (-1:ℝ) 1 := by
    rcases hz with rfl|rfl <;> constructor <;> linarith
  refine ⟨z • B,p,hp z q,by rwa [← eq],?_⟩
  intro i s hs
  have lo := div_pos hx (hu i)
  obtain ⟨hi,val⟩ := test i
  rw [← eq,smul_smul]
  have sign : s / u i * z = x / u i ∨ s / u i * z = -(x / u i) := by
    rcases hz with rfl|rfl <;> rcases hs with rfl|rfl
    · left; ring
    · right; ring
    · right; ring
    · left; ring
  rcases sign with e|e <;> rw [e]
  · exact ⟨(hp _ ⟨neg_one_lt_zero.trans lo,hi⟩).posSemidef,(max_le_iff.mp val).1⟩
  · exact ⟨(hp _ ⟨by linarith,by linarith⟩).posSemidef,(max_le_iff.mp val).2⟩

end RayForms
#print axioms RayForms.profile_point