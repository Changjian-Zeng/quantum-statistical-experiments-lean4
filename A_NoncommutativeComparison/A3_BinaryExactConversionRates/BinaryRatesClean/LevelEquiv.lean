import LevelTest

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid PeakForms SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder

variable {L : Type} [Fintype L] {v : L → ℝ} {g : Packet L → ℝ}
    {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}

theorem level_scale (r : Ordinary v g) (X : Packet L) (hx : Nonempty X.D)
    {u : ℝ} (hu : 0 < u) :
    ∃ Z : Packet L, Nonempty Z.D ∧ g Z = u ∧
      ∀ A : ∀ W : Packet L, Sq W.D, Compatible A →
        traceValue A (∑ j, v j) Z = u / g X * traceValue A (∑ j, v j) X := by
  have gx := r.pos X hx
  have p := div_pos hu gx
  let t := (u / g X) ^ (∑ j, v j)⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos p _
  have e : t ^ (∑ j, v j) = u / g X := Real.rpow_inv_rpow p.le r.degree.ne'
  refine ⟨packetOf (fun j => t • X.val j) (fun j => (X.hp j).smul ht), hx, ?_, ?_⟩
  · rw [(eval_ordinary r).scale X ht, e, div_mul_cancel₀ _ gx.ne']
  · intro A a
    rw [(trace_law r.degree a).scale X ht, e]

theorem peak_iff_level (r : Ordinary v g) (m : ∀ i, Compatible (M i)) :
    CommonPeak v g M ↔ LevelTest v g M := by
  rw [peak_iff_pair r m]
  constructor
  · intro p X Y hx hy a b
    obtain ⟨i, h⟩ := p X Y hx hy
    rw [a, b, one_mul] at h
    exact ⟨i, (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp h⟩
  · intro p X Y hx hy
    obtain ⟨A, ha, ga, ta⟩ := level_scale r X hx (by norm_num : (0 : ℝ) < 2)
    obtain ⟨B, hb, gb, tb⟩ := level_scale r Y hy (by norm_num : (0 : ℝ) < 1)
    obtain ⟨i, h⟩ := p A B ha hb ga gb
    rw [tb _ (m i), ta _ (m i)] at h
    have gx := r.pos X hx
    have gy := r.pos Y hy
    refine ⟨i, ?_⟩
    field_simp at h
    linarith

end ExteriorPowers

#print axioms ExteriorPowers.level_scale
#print axioms ExteriorPowers.peak_iff_level
