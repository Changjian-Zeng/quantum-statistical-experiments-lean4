import BothConclusion

noncomputable section
namespace SlopeForms
open QCert JointGrid CongruentForms CircleLimits

variable {L : Type} [Fintype L] {c : L → ℝ}

theorem circle_reweight {J : Type} {p : J → L → ℝ} {N M : J → ∀ W : Packet L, Sq W.D}
    {u : L → ℝ} (d : CircleLaw u p N M) (eq : degreePart u = degreePart c) :
    CircleLaw c p N M where
  left := d.left
  right := d.right
  cj := d.cj
  iv := d.iv
  nn := d.nn
  total := d.total
  atom := d.atom
  upper := d.upper
  scalar := by rw [← eq]; exact d.scalar
  blend := d.blend
  adjust := by rw [← eq]; exact d.adjust

theorem freq_normalized {u : L → ℝ} (h : ∑ i, u i = 1) : degreePart u = u := by
  funext i
  rw [degreePart, h, div_one]

theorem single_frequency [DecidableEq L] {b : L} {w : L → ℝ} (h : NegDegree b w c) :
    (∀ i, i ≠ b → 0 < degreePart c i) ∧ 0 ≤ degreePart c b ∧
    (∑ i, degreePart c i) = 1 ∧
    (∑ i, c i) = (-w b + ∑ i ∈ Finset.univ.erase b, w i * degreePart c i)⁻¹ := by
  obtain ⟨hd, nn, total, e, _⟩ := neg_degree_parts h
  exact ⟨fun i hi => div_pos (h.2.2.1 i hi) hd, nn b, total, by rw [← e, inv_inv]⟩

end SlopeForms
#print axioms SlopeForms.circle_reweight
#print axioms SlopeForms.freq_normalized
#print axioms SlopeForms.single_frequency
