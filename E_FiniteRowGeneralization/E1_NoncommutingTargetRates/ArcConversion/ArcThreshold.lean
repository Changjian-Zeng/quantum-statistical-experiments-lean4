import ArcRatios

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon CongruentForms
open OrderFamily Filter Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1100000
variable {T : Type}
open scoped ENNReal
variable [Fintype T] [DecidableEq T] {X Y : States T} {R : ℝ}

theorem real_sections {a b : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 ≤ t → (ENNReal.ofReal t ≤ a ↔ ENNReal.ofReal t ≤ b)) : a = b := by
  rcases lt_trichotomy a b with g|g|g
  · obtain ⟨t,u,v⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp g
    have p := h t t.property
    simp only [ENNReal.ofReal_coe_nnreal] at p
    exact (u.not_ge (p.mpr v.le)).elim
  · exact g
  obtain ⟨t,u,v⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp g
  have p := h t t.property
  simp only [ENNReal.ofReal_coe_nnreal] at p
  exact (u.not_ge (p.mp v.le)).elim

theorem necessary_cutoff (e : Respects X Y) (hr : 0 ≤ R)
    (h : ENNReal.ofReal R ≤ rate X Y) : cutoff X Y R :=
  cutoff_iff.mpr (table_directions e hr ((stable_cutoff e).mp h))

theorem necessary_gap (h : Strong X Y) : ∃ t : ℝ, 1 < t ∧ cutoff X Y t := by
  have t := (strong_criterion X Y).mpr h
  obtain ⟨n,m,hn,hm,p⟩ := t
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm' : (n : ℝ) < m := by exact_mod_cast hm
  have v := (one_lt_div hn').mpr hm'
  have u : (m:ℝ)/n ∈ ratios X Y := ⟨n,m,hn,p,rfl⟩
  have l : ENNReal.ofReal ((m:ℝ)/n) ≤ rate X Y := by
    rw [rate_blocks]
    exact le_sSup (Set.mem_image_of_mem ENNReal.ofReal u)
  exact ⟨(m:ℝ)/n,v,necessary_cutoff h.1 (one_pos.trans v).le l⟩

omit [DecidableEq T] in
theorem weak_of_lower_cut (e : Respects X Y) (h : ENNReal.ofReal 1 ≤ rate X Y) :
    Weak X Y := by
  refine ⟨e,fun f => ?_⟩
  simpa only [one_mul,f.property.1.unit] using (stable_cutoff e).mp h f.val f.property.1

omit [DecidableEq T] in
theorem strong_of_lower_cut (e : Respects X Y) (hr : 1 < R)
    (h : ENNReal.ofReal R ≤ rate X Y) : Strong X Y := by
  refine ⟨e,fun f => ?_⟩
  have z := (stable_cutoff e).mp h f.val f.property.1
  rw [f.property.1.unit] at z
  by_contra! v
  exact hr.not_ge ((le_mul_of_one_le_right (one_pos.trans hr).le v).trans z)

end PacketSystems
