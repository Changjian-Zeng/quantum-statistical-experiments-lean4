import BothConclusion

noncomputable section
namespace SlopeForms
open Matrix QCert JointGrid CongruentForms PeakForms CircleLimits SphereMoments
open scoped MatrixOrder ComplexOrder

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y : Packet L}

theorem single_peak_witness {R : ℝ} {J : Type} {p : J → L → ℝ}
    {N M : J → ∀ W : Packet L, Sq W.D}
    (h : Ordinary c g) (e : Expanding g) (d : CircleLaw c p N M) (s : StaticChecks p N)
    (q : ∀ i, p i = degreePart c →
      R * (-Real.log (traceValue (M i) (∑ l, c l) Y)) ≤
        -Real.log (traceValue (M i) (∑ l, c l) X)) :
    ∃ (I : Type) (F : I → ∀ W : Packet L, Sq W.D),
      (∀ i, Compatible (F i)) ∧ CommonPeak c g F ∧
      ∀ i, R * (-Real.log (traceValue (F i) (∑ l, c l) Y)) ≤
        -Real.log (traceValue (F i) (∑ l, c l) X) := by
  refine ⟨{i // p i = degreePart c}, fun i => M i.val, fun i => d.right i.val,
    ?_, fun i => q i.val i.property⟩
  exact RayForms.peak_from_direction h e (fun i => d.right i.val)
    (LayerForms.sphere_resolves h d (sphere_of_static h.degree d s))

end SlopeForms
#print axioms SlopeForms.single_peak_witness
