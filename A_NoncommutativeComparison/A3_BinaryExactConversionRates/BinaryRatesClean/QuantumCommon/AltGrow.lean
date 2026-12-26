import QuantumCommon.AltStep
import QuantumCommon.AltSepScale
import QuantumCommon.AltSepFloor
import QuantumCommon.AltHellyScale

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


variable {u : WinFace X} {v : WinFace Y} {r t L p : ℝ} {C : Sq (u.W × v.W)}

theorem altLevel_grow (hc : 0 < c) (hr : 1 < r) (hw : WinFits u v c L)
    (h : AltLevel u v c t C) : AltLevel u v (c*r) (t + winAllowance L r) C := by
  refine ⟨h.1,fun s => ?_⟩
  refine altPath_step (t := s.val) (a := 0) (b := winAllowance L r)
    u v h.1 (h.2 s) (by rw [add_zero]) (by simp) ?_
  intro j
  have hh := winShift_down (mul_pos (inv_pos.mpr hc)
    (inv_pos.mpr (v.weakPos.eigenvalues_pos j))) (hw.2 j) hr s.property
  rw [show (c*r)⁻¹ * (v.weakPos.1.eigenvalues j)⁻¹ =
    c⁻¹ * (v.weakPos.1.eigenvalues j)⁻¹ / r by rw [mul_inv,div_eq_mul_inv]; ring]
  exact le_sub_iff_add_le.mp hh

theorem altBest_strict (hc : 0 < c) (hp : c < p) {z : ℝ}
    (h : AltBest u v c t) (h' : AltBest u v p z) : t < z := by
  obtain ⟨C,hC⟩ := (h t).mpr le_rfl
  obtain ⟨L,_,hw⟩ := winFits_some u v c
  have hr := (one_lt_div hc).mpr hp
  have ha := altLevel_grow hc hr hw hC
  rw [mul_div_cancel₀ _ hc.ne'] at ha
  exact (lt_add_of_pos_right t (mul_pos (Real.log_pos hr) (Real.exp_pos _))).trans_le
    ((h' _).mp ⟨C,ha⟩)

theorem altMaxFloor_strict (u : WinFace X) (v : WinFace Y)
    (hn : (altDomain u v).Nonempty) : StrictMonoOn (altMaxFloor u v) (Set.Ioi 0) :=
  fun _ ha _ hb h => altBest_strict ha h (altMaxFloor_best u v hn ha) (altMaxFloor_best u v hn hb)

theorem altScale_threshold (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) :
    ∃ p : ℝ, 1 ≤ p ∧ p ≤ altScale u v ∧ (p = 1 ∨ altMaxFloor u v p = 0) ∧
      ∀ c : ℝ, 1 ≤ c →
        ((∃ Ψ, WinMeets u v Ψ c) ↔ p ≤ c) ∧
        (altMaxFloor u v c < 0 ↔ c < p) ∧ (p < c → 0 < altMaxFloor u v c) := by
  obtain ⟨p,⟨hp,hp'⟩,hm⟩ := altScale_least (hx 0).1 (hy 0).1 u v
    (altScale_some hx hy u v)
  have hn := altDomain_nonempty hx hy u v
  obtain ⟨C,hC⟩ := altDomain_nonempty hx hy u v
  obtain ⟨Ψ,_,he,_⟩ := winSDP_iff.mp hC
  have h₁ (a) (ha : 1 ≤ a) := altBest_iff (hx 0).1 (hy 0).1 ha
    (altMaxFloor_best u v hn (zero_lt_one.trans_le ha))
  have h₀ := (h₁ p hp).mp hp'
  refine ⟨p,hp,hm ⟨le_max_left _ _,Ψ,altScale_each (hx 0).1 (hy 0).1 u v Ψ he le_rfl⟩,?_,?_⟩
  · by_cases h : 0 ≤ altMaxFloor u v 1
    · exact Or.inl (le_antisymm (hm ⟨le_rfl,(h₁ 1 le_rfl).mpr h⟩) hp)
    have hc := (altMaxFloor_continuousOn u v).mono
      (show Set.Icc 1 p ⊆ Set.Ioi (0:ℝ) from fun _ h => zero_lt_one.trans_le h.1)
    obtain ⟨a,ha,heq⟩ := intermediate_value_Icc hp hc
      (show 0 ∈ Set.Icc (altMaxFloor u v 1) (altMaxFloor u v p) from ⟨(not_le.mp h).le,h₀⟩)
    have hh := hm (show a ∈ {x | 1 ≤ x ∧ ∃ Ψ, WinMeets u v Ψ x} from
      ⟨ha.1,(h₁ a ha.1).mpr heq.ge⟩)
    exact Or.inr ((congrArg _ (le_antisymm hh ha.2)).trans heq)
  · intro d hd
    have ht (h : p < d) : 0 < altMaxFloor u v d :=
      h₀.trans_lt (altMaxFloor_strict u v hn (zero_lt_one.trans_le hp)
        (zero_lt_one.trans_le hd) h)
    have ha : (∃ Ψ, WinMeets u v Ψ d) ↔ p ≤ d := by
      refine ⟨fun h => hm ⟨hd,h⟩,fun h => ?_⟩
      rcases h.eq_or_lt with rfl|hlt
      · exact hp'
      exact (h₁ d hd).mpr (ht hlt).le
    exact ⟨ha,by rw [← not_le,← h₁ d hd,ha,not_le],ht⟩

end QuantumCommon
