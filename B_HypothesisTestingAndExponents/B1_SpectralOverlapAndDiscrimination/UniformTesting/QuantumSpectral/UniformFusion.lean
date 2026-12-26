import QuantumSpectral.UniformBasis
import QuantumSpectral.UniformTypes
import QuantumSpectral.PairEquality
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

private theorem single_effect {X Y : Space m} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (d r : ℝ) (n : ℕ) :
    ∃ T : Space (m^n), Eff T ∧
      scale d n * (matTensorPow X n * (1-T)).trace.re +
      scale r n * (matTensorPow Y n * T).trace.re ≤ blockLoss {X} {Y} d r n := by
  obtain ⟨T,ht,h⟩ := block_optimal_psd isCompact_singleton isCompact_singleton
    (singleton_nonempty X) (singleton_nonempty Y) (by simpa) (by simpa) d r n
  refine ⟨T,ht,?_⟩
  simpa only [blockRows, Set.image_singleton,Set.mem_singleton_iff,forall_eq,risk,
    Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul] using h

private theorem use_cover {I J : Type} [Fintype I] [Fintype J]
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
    (cs : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (cr : ∀ X ∈ R, ∀ Y ∈ R, X * Y = Y * X) (d r : ℝ) (n : ℕ)
    (f : I → ↥S) (g : J → ↥R)
    (hf : ∀ X ∈ S, matTensorPow X n ≤ ∑ i, matTensorPow (f i).val n)
    (hg : ∀ Y ∈ R, matTensorPow Y n ≤ ∑ j, matTensorPow (g j).val n) :
    blockLoss S R d r n ≤
      8 * ∑ i, ∑ j, blockLoss {(f i).val} {(g j).val} d r n := by
  let A := fun i => (f i).val
  let B := fun j => (g j).val
  have ha := fun i => hs (A i) (f i).property
  have hb := fun j => hr (B j) (g j).property
  choose T ht h using fun i j => single_effect (ha i) (hb j) d r n
  obtain ⟨E,he,le⟩ := fusion (iid A n) (iid B n)
    (fun i => iid_positive (ha i) n) (fun j => iid_positive (hb j) n)
    (iid_commute A (fun i j => cs _ (f i).property _ (f j).property) n)
    (iid_commute B (fun i j => cr _ (g i).property _ (g j).property) n)
    _ _ (scale_pos d n).le (scale_pos r n).le T ht
  have pu : IsPositiveFamily (blockRows S d n) := by
    rw [← left_root_psd S hs]
    exact positive_left _ _
  have pv : IsPositiveFamily (blockRows R r n) := by
    rw [← right_root_psd R hr]
    exact positive_right _ _
  refine Allows.loss_le pu pv (ns.image _) (nr.image _) ⟨E,he,?_⟩
  rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩
  simp only [risk, Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  have l := trace_mono he.2 (hf X hX)
  have u := trace_mono he.1 (hg Y hY)
  rw [trace_mul_comm, trace_mul_comm (1-E)] at l
  rw [trace_mul_comm, trace_mul_comm E] at u
  exact (add_le_add (mul_le_mul_of_nonneg_left l (scale_pos d n).le)
    (mul_le_mul_of_nonneg_left u (scale_pos r n).le)).trans (le.trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => h i j) (by norm_num)))

variable (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
    (cs : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (cr : ∀ X ∈ R, ∀ Y ∈ R, X * Y = Y * X)
include ks kr ns nr hs hr cs cr

/-- The pair may depend on the block length. The left hand side optimizes
one effect against both full families. -/
theorem uniform_representative (d r : ℝ) (n : ℕ) :
    ∃ x : S, ∃ y : R, blockLoss S R d r n ≤
      8 * ((n:ℝ)+1)^(2*m) * blockLoss {x.val} {y.val} d r n := by
  classical
  obtain ⟨U,hu,h⟩ := uniform_basis hs cs
  obtain ⟨V,hv,k⟩ := uniform_basis hr cr
  obtain ⟨f,hf⟩ := uniform_types ks ns U hu h n
  obtain ⟨g,hg⟩ := uniform_types kr nr V hv k n
  let I := Fin m → Fin (n+1)
  let a (p : I × I) := blockLoss {(f p.1).val} {(g p.2).val} d r n
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  refine ⟨f p.1, g p.2, (use_cover ns nr hs hr cs cr d r n f g hf hg).trans ?_⟩
  calc
    _ ≤ 8 * ∑ _i : I, ∑ _j : I, a p := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hp (i,j) (Finset.mem_univ _)) (by norm_num)
    _ = 8 * ((n:ℝ)+1)^(2*m) * a p := by
      simp only [Finset.sum_const,Finset.card_univ,I,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,two_mul,pow_add]
      ring

end QuantumSpectral

#print axioms QuantumSpectral.uniform_representative
