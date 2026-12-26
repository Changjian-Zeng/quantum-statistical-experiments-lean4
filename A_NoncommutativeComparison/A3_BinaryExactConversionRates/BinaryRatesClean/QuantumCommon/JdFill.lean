import QuantumCommon.Joint
import QuantumCommon.SpanConst
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2000000
variable {I O D E τ : Type} [Fintype I] [Fintype O] [Fintype D] [Fintype E]
    [DecidableEq I] [DecidableEq O] [DecidableEq D]


omit [DecidableEq O] in
theorem jdNormalize {X Y : Matrix O O ℂ} (hy : IsQuantumState Y) (h : X.PosSemidef) :
    ∃ T : Matrix O O ℂ, IsQuantumState T ∧ X.trace • T = X := by
  by_cases he : X.trace = 0
  · exact ⟨Y,hy,by rw [he,zero_smul,h.trace_eq_zero_iff.mp he]⟩
  have hp : 0 < X.trace := lt_of_le_of_ne h.trace_nonneg (Ne.symm he)
  refine ⟨X.trace⁻¹ • X,⟨h.smul (inv_nonneg.mpr hp.le),?_⟩,?_⟩
  · simp [trace_smul,he]
  · exact smul_inv_smul₀ he X

theorem jdFill {G : Matrix D D ℂ} {B : Matrix O O ℂ}
    (hg : G.PosSemidef) (hb : IsQuantumState B) :
    ∃ r : ℕ, ∃ K : Fin r → Matrix O D ℂ,
      (∑ j, (K j)ᴴ * K j) = G ∧
      ∀ X : Matrix D D ℂ, (∑ j, K j * X * (K j)ᴴ) = (G * X).trace • B := by
  obtain ⟨A,ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hg.nonneg
  rw [Matrix.star_eq_conjTranspose] at ha
  obtain ⟨Φ,hΦ⟩ := constant_state_channel D B hb
  refine ⟨_,fun j => Φ.kraus j * A, (kraus_gram Φ A).trans ha.symm,fun X => ?_⟩
  rw [← kraus_outputs,hΦ,ha,Matrix.trace_mul_cycle]

omit [DecidableEq I] [DecidableEq D] in
theorem jdTrace (L : E → Matrix I D ℂ) (T : Matrix D D ℂ) :
    (∑ j, L j * T * (L j)ᴴ).trace = ((∑ j, (L j)ᴴ * L j) * T).trace := by
  rw [Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_sum]
  exact Finset.sum_congr rfl fun j _ => Matrix.trace_mul_cycle _ _ _

variable [Fintype τ]
omit [DecidableEq I] [DecidableEq O] [DecidableEq D] in
theorem jdResidual_trace (A : Matrix I D ℂ) (T : τ → Matrix D D ℂ)
    (Y : τ → Matrix O O ℂ) (L : E → Matrix O D ℂ) (G : τ → Matrix D D ℂ)
    (hx : ∀ j, (A * T j * Aᴴ).trace = 1) (hy : ∀ j, (Y j).trace = 1)
    (hg : (∑ e, (L e)ᴴ * L e) + ∑ j, G j = Aᴴ * A)
    (ho : ∀ j k, j ≠ k → (G j * T k).trace = 0) (k : τ) :
    (Y k - ∑ e, L e * T k * (L e)ᴴ).trace = (G k * T k).trace := by
  have h := hx k
  rw [Matrix.trace_mul_cycle,← hg,Matrix.add_mul,trace_add,show ((∑ j, G j) * T k).trace = ∑ j, (G j * T k).trace by rw [Matrix.sum_mul,trace_sum],
    Finset.sum_eq_single k (fun j _ hj => ho j k hj) (by simp)] at h
  rw [trace_sub,hy,jdTrace,← h,add_sub_cancel_left]

theorem jdResidual_exact [Nonempty O] (A : Matrix I D ℂ) (T : τ → Matrix D D ℂ)
    (Y : τ → Matrix O O ℂ) (L : E → Matrix O D ℂ) (G : τ → Matrix D D ℂ)
    (hx : ∀ j, (A * T j * Aᴴ).trace = 1) (hy : ∀ j, IsQuantumState (Y j))
    (hg : (∑ e, (L e)ᴴ * L e) + ∑ j, G j = Aᴴ * A)
    (ho : ∀ j k, j ≠ k → (G j * T k).trace = 0)
    (hp : ∀ j, (G j).PosSemidef)
    (hz : ∀ j, (Y j - ∑ e, L e * T j * (L e)ᴴ).PosSemidef) :
    Exact (fun j => A * T j * Aᴴ) Y := by
  classical
  choose B hB he using fun j => jdNormalize (hy j) (hz j)
  choose r K hK hf using fun j => jdFill (hp j) (hB j)
  let V : E ⊕ (Σ j, Fin (r j)) → Matrix O D ℂ := Sum.elim L (fun x => K x.1 x.2)
  let e := (Fintype.equivFin (E ⊕ (Σ j, Fin (r j)))).symm
  apply (unrestricted_iff _ _).mpr
  apply (gram_family_iff _ Fintype.card_pos _ _ _).mpr
  refine ⟨_,fun t => V (e t),fun _ => rank_le_card_height _,?_,fun k => ?_⟩
  · rw [Fintype.sum_equiv e _ (fun x => (V x)ᴴ * V x) (fun _ => rfl)]
    simpa only [Fintype.sum_sum_type,Fintype.sum_sigma,V,Sum.elim_inl,Sum.elim_inr,hK] using hg
  · rw [Fintype.sum_equiv e _ (fun x => V x * T k * (V x)ᴴ) (fun _ => rfl)]
    simp only [Fintype.sum_sum_type,Fintype.sum_sigma,V,Sum.elim_inl,Sum.elim_inr,hf]
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [ho j k hj,zero_smul]) (by simp),
      ← jdResidual_trace A T Y L G hx (fun j => (hy j).2) hg ho k,he,add_sub_cancel]

def JdResidual (A : Matrix I D ℂ) (T : τ → Matrix D D ℂ) (Y : τ → Matrix O O ℂ) : Prop :=
  ∃ (r : ℕ) (L : Fin r → Matrix O D ℂ) (G : τ → Matrix D D ℂ),
    ((∑ e, (L e)ᴴ * L e) + ∑ j, G j = Aᴴ * A) ∧
    (∀ j k, j ≠ k → (G j * T k).trace = 0) ∧
    (∀ j, (G j).PosSemidef) ∧
    ∀ j, (Y j - ∑ e, L e * T j * (L e)ᴴ).PosSemidef

theorem jdResidual_iff [Nonempty O] (A : Matrix I D ℂ) (T : τ → Matrix D D ℂ)
    (Y : τ → Matrix O O ℂ) (hx : ∀ j, (A * T j * Aᴴ).trace = 1)
    (hy : ∀ j, IsQuantumState (Y j)) :
    Exact (fun j => A * T j * Aᴴ) Y ↔ JdResidual A T Y := by
  constructor
  · intro h
    obtain ⟨r,L,_,hg,ho⟩ := (gram_family_iff _ Fintype.card_pos A T Y).mp
      ((unrestricted_iff _ _).mp h)
    refine ⟨r,L,fun _ => 0,by simp [hg],by simp,fun _ => PosSemidef.zero,fun j => ?_⟩
    rw [ho,sub_self]
    exact PosSemidef.zero
  · rintro ⟨r,L,G,hg,ho,hp,hz⟩
    exact jdResidual_exact A T Y L G hx hy hg ho hp hz

end QuantumCommon
