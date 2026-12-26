import QuantumCommon.IndexEntireFrameFactor

/-! A positive two-dimensional representative in any prescribed frequency order. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1500000

variable {A B S : Sq (Fin 2)}

theorem index_gauge_gap (hs : S.IsHermitian) (d : Fin 2 → ℝ) :
    (∑ i, colMass S i * d i ^ 2) - (realDiag d * S * realDiag d * S).trace.re =
      (d 0 - d 1) ^ 2 * Complex.normSq (S 0 1) := by
  have he : S 1 0 = star (S 0 1) := by
    simpa only [conjTranspose_apply] using (congrArg (fun U : Sq (Fin 2) => U 1 0) hs.eq).symm
  simp only [colMass, hs.eq, realDiag, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.diagonal_apply, he, Complex.normSq_apply]
  norm_num [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- One unitary change of basis realizes both rows and every scalar identity.
The permutation may be chosen after the frequency list has been extracted. -/
theorem index_gauge (ha : State A) (hb : State B) :
    ∃ d : Fin 2 → ℝ, (∀ i, 0 < d i) ∧ (A ≠ B → d 0 ≠ d 1) ∧
      ∀ e : Equiv.Perm (Fin 2), ∃ S : Sq (Fin 2), S.PosDef ∧
        Exact (binaryRows A B) (binaryRows (S * S) (S * realDiag (d ∘ e) * S)) ∧
        Exact (binaryRows (S * S) (S * realDiag (d ∘ e) * S)) (binaryRows A B) ∧
        (∀ t ∈ Set.Icc (0:ℝ) 1, commonProfile A B t =
          ∑ i, colMass S i * Real.exp (Real.log ((d ∘ e) i) * t)) ∧
        meanPair A B B = (realDiag (d ∘ e) * S * realDiag (d ∘ e) * S).trace.re ∧
        indexQuadratic A B = (∑ i, colMass S i * ((d ∘ e) i)^2) ∧
        indexQuadratic A B - meanPair A B B =
          ((d ∘ e) 0 - (d ∘ e) 1)^2 * Complex.normSq (S 0 1) := by
  obtain ⟨V,d,hv,hd,ea,eb⟩ := exists_congruence_pair ha.1 hb.1
  refine ⟨d,hd,?_,fun e => ?_⟩
  · intro hne hh
    apply hne
    apply equal_of_constant_log_ratio ha.2 hb.2 hv hd ea eb
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hh]
  · obtain ⟨W,ha',hb'⟩ := index_gauge_permute (d := d) ea eb e
    have hw : IsUnit W := isUnit_of_mul_isUnit_left (ha' ▸ ha.1.isUnit : IsUnit (W * Wᴴ))
    have hd' (i : Fin 2) : 0 < (d ∘ e) i := hd (e i)
    obtain ⟨U,S,hu,hu',hs,he,hp⟩ := index_gauge_factor ha.1 ha'
    obtain ⟨hf,hg⟩ := index_gauge_channels hu hu' he hs ha' hb'
    have hm := index_gauge_mean hu he hp hs hb'
    have hc := index_gauge_mass hu he
    have hq : indexQuadratic A B = ∑ i, colMass S i * ((d ∘ e) i)^2 := by
      rw [indexQuadratic_coordinates ha.1 hw hd' ha' hb',hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_two,Real.exp_add,Real.exp_log (hd' i),sq]
    refine ⟨S,hs,hf,hg,?_,hm,hq,?_⟩
    · intro t ht
      rw [profile_faithful_coordinates hw hd' ha' hb' ht, hc, pressure]
      simp only [mul_comm t]
    · rw [hq,hm]
      exact index_gauge_gap hs.1 _

end QuantumCommon
