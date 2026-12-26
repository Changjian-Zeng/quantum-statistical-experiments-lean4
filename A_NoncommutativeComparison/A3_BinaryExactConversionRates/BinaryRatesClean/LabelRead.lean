import LabelIntegral

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid ExteriorPowers CircleLimits SphereMoments

variable {L : Type} [Fintype L] [Nonempty L] {J : Type*} {c : L → ℝ}
    {p : J → L → ℝ} {N M : J → ∀ W : Packet L, Sq W.D}

def LabelRead (p : J → L → ℝ) (N : J → ∀ W : Packet L, Sq W.D)
    (k : J → (Unit → ℂ) → L) : Prop :=
  ∀ (i : J) (W : Packet L) (y : L → ℝ) (x : W.D → ℂ),
    IsGLB {a | ∃ P, vecAt P 0 = x ∧ labelEnergy W y (k i) P = a}
      (Real.exp (slope (p i) y) * inverseForm (N i W) x)

theorem disk_of_read (hd : 0 < ∑ i, c i) (d : CircleLaw c p N M)
    (k : J → (Unit → ℂ) → L) (m : ∀ i l, MeasurableSet {w | k i w = l})
    (u : ∀ f : (Unit → ℂ) → L, (∀ l, MeasurableSet {w | f w = l}) → ∃ i, k i = f)
    (r : LabelRead p N k) (W : Packet L) (y : L → ℝ) :
    DiskLaw (envelope p N W y) (labelMin W y) := by
  have : Nonempty J := (d.data hd).has.nonempty
  rw [disk_law_iff]
  intro x
  constructor
  · rintro _ ⟨P, e, rfl⟩
    obtain ⟨f, mf, a⟩ := label_select W y P
    obtain ⟨i, rfl⟩ := u f mf
    exact ((envelope_le_term (p := p) d.left W y x i).trans
      ((r i W y x).1 ⟨P, e, rfl⟩)).trans_eq a
  · intro b hb
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    apply (r i W y x).2
    rintro _ ⟨P, e, rfl⟩
    exact (hb ⟨P, e, rfl⟩).trans (label_bound W y (k i) (m i) P)

end SphereCalculus

#print axioms SphereCalculus.LabelRead
#print axioms SphereCalculus.disk_of_read
