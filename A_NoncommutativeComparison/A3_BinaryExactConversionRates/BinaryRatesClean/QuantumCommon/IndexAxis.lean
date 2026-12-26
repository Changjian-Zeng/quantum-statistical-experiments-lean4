import QuantumCommon.IndexEntireFrameGauge
import QuantumCommon.IndexDegreeQubit
import QuantumCommon.IndexReorder

/-! Keep the simultaneous unitary itself, including after a change in
the order of the two generalized eigenvalues. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 2200000

variable {A B C D S T U V : Sq (Fin 2)}

def IndexAxis (A B S U : Sq (Fin 2)) (d : Fin 2 → ℝ) : Prop :=
  S.PosDef ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ A = U * (S*S) * Uᴴ ∧
  B = U * (S*realDiag d*S) * Uᴴ ∧
  (∀ t ∈ Set.Icc (0:ℝ) 1, commonProfile A B t =
    ∑ i, colMass S i * Real.exp (Real.log (d i) * t)) ∧
  (∑ i, colMass S i * (d i)^2) - meanPair A B B =
    (d 0 - d 1)^2 * Complex.normSq (S 0 1)

theorem indexAxis_exists (ha : State A) (hb : State B) :
    ∃ d : Fin 2 → ℝ, (∀ i, 0 < d i) ∧ (A ≠ B → d 0 ≠ d 1) ∧
    ∀ e : Equiv.Perm (Fin 2), ∃ S U, IndexAxis A B S U (d ∘ e) := by
  obtain ⟨V,d,hv,hd,ea,eb⟩ := exists_congruence_pair ha.1 hb.1
  refine ⟨d,hd,?_,fun e => ?_⟩
  · intro hne hh
    apply hne
    apply equal_of_constant_log_ratio ha.2 hb.2 hv hd ea eb
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hh]
  · obtain ⟨W,ha',hb'⟩ := index_gauge_permute (d := d) ea eb e
    have hw : IsUnit W := isUnit_of_mul_isUnit_left (ha' ▸ ha.1.isUnit : IsUnit (W * Wᴴ))
    obtain ⟨U,S,hu,hu',hs,he,hp⟩ := index_gauge_factor ha.1 ha'
    refine ⟨S,U,hs,hu,hu',?_,?_,?_,?_⟩
    · rw [ha',he,conjTranspose_mul,hs.1.eq]
      simp only [Matrix.mul_assoc]
    · rw [hb',he,conjTranspose_mul,hs.1.eq]
      simp only [Matrix.mul_assoc]
    · intro t ht
      rw [profile_faithful_coordinates hw (fun i => hd (e i)) ha' hb' ht,
        index_gauge_mass hu he, pressure]
      simp only [Function.comp_apply,mul_comm t]
    · rw [index_gauge_mean hu he hp hs hb']
      exact index_gauge_gap hs.1 _

theorem indexAxis_unitary {d : Fin 2 → ℝ} (hd : ∀ i, 0 < d i) (hd' : d 0 ≠ d 1)
    (hx : IndexAxis A B S U d) (hy : IndexAxis C D T V d)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, commonProfile A B t = commonProfile C D t)
    (hm : meanPair A B B = meanPair C D D) :
    ∃ W : Sq (Fin 2), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ A = W*C*Wᴴ ∧ B = W*D*Wᴴ := by
  obtain ⟨hs,hu,hu',ea,eb,hp,hg⟩ := hx
  obtain ⟨ht,hv,hv',ec,ed,hq,hf⟩ := hy
  have hw : colMass S = colMass T := by
    apply indexFrequency_weights (indexFrequency_log hd hd')
    intro t hst
    rw [← hp t hst,← hq t hst,h t hst]
  rw [hw,hm] at hg
  have he := mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hd')) (hg.symm.trans hf)
  obtain ⟨p,h1,h2,h3⟩ := indexDegree_qubit_phase ht hs hw.symm he.symm
  let P := diagonal p
  have hmul (R L : Sq (Fin 2)) : P * (R * L) * Pᴴ = P * R * Pᴴ * (P * L * Pᴴ) := by
    simp only [P, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal p)ᴴ (diagonal p), h1,Matrix.one_mul]
  have heq : P * realDiag d * Pᴴ = realDiag d := by
    have : P * realDiag d = realDiag d * P := by
      simp only [P,realDiag,diagonal_mul_diagonal,mul_comm]
    rw [this, Matrix.mul_assoc, show P * Pᴴ = 1 from h2, Matrix.mul_one]
  have hcancel (R : Sq (Fin 2)) :
      U * P * Vᴴ * (V * R * Vᴴ) * (U * P * Vᴴ)ᴴ = U * (P * R * Pᴴ) * Uᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul]
  refine ⟨U * P * Vᴴ,?_,?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hu,Matrix.one_mul,
      ← Matrix.mul_assoc Pᴴ P,show Pᴴ * P = 1 from h1,hv']
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hv,Matrix.one_mul,
      ← Matrix.mul_assoc P Pᴴ,show P * Pᴴ = 1 from h2,hu']
  · rw [ea,ec,hcancel,hmul,h3]
  · rw [eb,ed,hcancel,hmul,hmul,heq,h3]

end QuantumCommon
