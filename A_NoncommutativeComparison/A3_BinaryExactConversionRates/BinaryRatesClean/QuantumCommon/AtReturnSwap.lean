import QuantumCommon.AtReturnRay
import QuantumCommon.JdJoint

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

variable {I G U V : Type} [Fintype I] [Fintype G] [Fintype U] [Fintype V]
    {z : Fin 2 → U → ℂ} {y : Fin 2 → V → ℂ} {t : ℝ}

theorem atReturn_phase (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (he : ‖star (z 0) ⬝ᵥ z 1‖ = t) :
    ∃ w : Fin 2 → U → ℂ, (fun i => vecProj (z i)) = (fun i => vecProj (w i)) ∧
      ∀ i j, star (w i) ⬝ᵥ w j = ((if i = j then 1 else t : ℝ) : ℂ) := by
  let c := star (z 0) ⬝ᵥ z 1
  change ‖c‖ = t at he
  have h : ∃ u : ℂ, u * star u = 1 ∧ u * c = (t:ℂ) := by
    by_cases hc : c = 0
    · refine ⟨1,by simp,?_⟩
      simp [← he,hc]
    have hn : ‖(t:ℂ) / c‖ = 1 := by
      rw [norm_div,← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hc)]
    refine ⟨(t:ℂ) / c,?_,div_mul_cancel₀ _ hc⟩
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    simp
  obtain ⟨u,hu,hc⟩ := h
  have h1 : star (u • z 1) ⬝ᵥ (u • z 1) = 1 := by
    rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      hz,mul_one,mul_comm,hu]
  have h2 : star (z 0) ⬝ᵥ (u • z 1) = (t:ℂ) := by
    rw [dotProduct_smul,smul_eq_mul]
    exact hc
  have h3 : star (u • z 1) ⬝ᵥ z 0 = (t:ℂ) := by
    rw [star_dotProduct,h2,Complex.star_def,Complex.conj_ofReal]
  refine ⟨![z 0,u • z 1],?_,?_⟩
  · funext i
    fin_cases i
    · rfl
    change vecProj (z 1) = vecProj (u • z 1)
    ext a b : 1
    simp only [vecProj,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
    linear_combination - (z 1 a * star (z 1 b)) * hu
  · intro i j
    fin_cases i <;> fin_cases j
    · exact (hz 0).trans Complex.ofReal_one.symm
    · exact h2
    · exact h3
    · exact h1.trans Complex.ofReal_one.symm

variable [DecidableEq I] [DecidableEq G] [DecidableEq U] [DecidableEq V]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq U} {W : Fin 2 → Sq V}
    {a b : ℕ}

theorem atReturn_sameGram [Nonempty V]
    (hg : ∀ i j, star (z i) ⬝ᵥ z j = star (y i) ⬝ᵥ y j) :
    Exact (fun i => vecProj (z i)) (fun i => vecProj (y i)) := by
  let A : Fin 2 → Matrix U Unit ℂ := fun i => .of fun a _ => z i a
  let B : Fin 2 → Matrix V Unit ℂ := fun i => .of fun a _ => y i a
  have hA : (fun i => vecProj (z i)) = fun i => A i * (A i)ᴴ := by
    funext i
    ext a b : 1
    simp [A,Matrix.mul_apply,vecProj,vecMulVec_apply]
  rw [hA]
  apply (unrestricted_iff _ _).mpr
  apply (joint_gram_iff _ Fintype.card_pos A _).mpr
  refine ⟨1,fun _ => assemble B,fun _ => rank_le_card_height _,?_,?_⟩
  · rw [Fintype.sum_unique]
    ext x y : 1
    exact (hg x.1 y.1).symm
  · intro i
    rw [Fintype.sum_unique]
    change B i * (B i)ᴴ = _
    ext a b : 1
    simp [B,Matrix.mul_apply,vecProj,vecMulVec_apply]

theorem atReturn_transport (e : Exact R W) (h : JdSupply X W Y a b) :
    JdSupply X R Y a b := by
  intro c hc
  obtain ⟨m,hm,g⟩ := h c hc
  exact ⟨m,hm,exact_trans (exact_kron (exact_power e m) (exact_id (fcBlock X (c*m*a)))) g⟩

theorem atReturn_swap_nonneg (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (ht : 0 ≤ t) (hu : t ≤ 1) (he : ‖star (z 0) ⬝ᵥ z 1‖ = t) :
    JdSupply X (fun i => vecProj (z i)) Y a b ↔
      JdSupply X (fun i => vecProj (jdGramRays t i)) Y a b := by
  have : Nonempty U := by
    by_contra h
    have : IsEmpty U := not_nonempty_iff.mp h
    have hp := hz 0
    simp [dotProduct] at hp
  obtain ⟨w,hw,hg⟩ := atReturn_phase hz he
  rw [hw]
  exact ⟨atReturn_transport (atReturn_sameGram (fun i j =>
      (jdGram_overlap ht hu i j).trans (hg i j).symm)),
    atReturn_transport (atReturn_sameGram (fun i j =>
      (hg i j).trans (jdGram_overlap ht hu i j).symm))⟩

theorem atReturn_swap (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (ht : 0 < t) (hu : t ≤ 1) (he : ‖star (z 0) ⬝ᵥ z 1‖ = t) :
    JdSupply X (fun i => vecProj (z i)) Y a b ↔
      JdSupply X (fun i => vecProj (jdGramRays t i)) Y a b :=
  atReturn_swap_nonneg hz ht.le hu he

end QuantumCommon
