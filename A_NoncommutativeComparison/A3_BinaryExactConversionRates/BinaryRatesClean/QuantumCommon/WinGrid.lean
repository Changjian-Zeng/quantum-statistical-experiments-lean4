import QuantumCommon.WinMesh
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I U V : Type} [Fintype U] [Fintype V] {x : U → ℝ} {y : V → ℝ}
    {c r : ℝ}

/-- A single finite rational set is fixed before the effects and their common
    underlying space. The mesh depends on the two spectra and the slack. -/
theorem winGrid (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hc : 0 < c) (hr : 1 < r) :
    ∃ T : Finset ℚ, (∀ q ∈ T, WinLabel q) ∧
      ∀ (I : Type) (P : U → Sq I) (Q : V → Sq I),
        (∀ i, (P i).PosSemidef) → (∀ j, (Q j).PosSemidef) → (∑ i, P i) = ∑ j, Q j →
        (∀ q ∈ T, WinSample P Q x y c (q:ℝ)) → WinMoment P Q x y (c*r*r) := by
  have hr' : 0 < r := by linarith
  obtain ⟨δ,hδ,h₁⟩ := winMesh_gap Finset.univ (fun i => 1*(x i)⁻¹)
    (fun i => r*(x i)⁻¹) (fun i => by have := hx i; positivity)
    (fun i => mul_lt_mul_of_pos_right hr (inv_pos.mpr (hx i)))
  have hm : r*(c*r*r)⁻¹ < 1*c⁻¹ := by
    rw [one_mul,← div_eq_mul_inv,← one_div,div_lt_div_iff₀ (by positivity) hc]
    nlinarith [mul_lt_mul_of_pos_left hr (by positivity : 0 < c*r)]
  obtain ⟨ε,hε,h₂⟩ := winMesh_gap Finset.univ (fun j => r*(c*r*r)⁻¹*(y j)⁻¹)
    (fun j => 1*c⁻¹*(y j)⁻¹) (fun j => by have := hy j; positivity)
    (fun j => mul_lt_mul_of_pos_right hm (inv_pos.mpr (hy j)))
  obtain ⟨T,hT,hn⟩ := winNet (lt_min hδ hε)
  refine ⟨T,hT,fun I P Q hp hq hsum h s hl hu hs => ?_⟩
  obtain ⟨q,hqt,hq'⟩ := hn s ⟨hl,hu⟩
  rw [lt_min_iff] at hq'
  obtain ⟨ha,hb,hne⟩ := hT q hqt
  have h₃ := binEval_mono hp (fun i => h₁ i (Finset.mem_univ _) (q:ℝ) s
    ⟨ha.le,hb.le⟩ (by rw [abs_sub_comm]; exact hq'.1))
  have h₄ := binEval_mono hq (fun j => h₂ j (Finset.mem_univ _) s (q:ℝ) ⟨hl,hu⟩ hq'.2)
  have h₅ := (winMesh_iff hsum hx hy hc one_pos hne).mp (h q hqt)
  apply (winMesh_iff hsum hx hy (by positivity : 0 < c*r*r) hr' hs).mpr
  simpa only [sub_add_sub_cancel] using (h₃.add h₅).add h₄

end QuantumCommon
