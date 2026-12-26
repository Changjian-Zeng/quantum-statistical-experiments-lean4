import QuantumSpectral.UniformRoots
import QuantumSpectral.UniformHarmonic
import QuantumSpectral.UniformCount
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

private theorem scale_cover {I : Type} [Fintype I] {X : Space m} (f : I → Space m)
    (d : ℝ) (n : ℕ) (h : matTensorPow X n ≤ ∑ i, matTensorPow (f i) n) :
    (scale d n : ℂ) • matTensorPow X n ≤ ∑ i, (scale d n : ℂ) • matTensorPow (f i) n := by
  rw [← Finset.smul_sum, Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul (Complex.zero_le_real.mpr (scale_pos d n).le)

private theorem scale_commutes {I : Type} (f : I → Space m)
    (comm : ∀ i j, f i * f j = f j * f i) (d : ℝ) (n : ℕ) (i j : I) :
    ((scale d n : ℂ) • matTensorPow (f i) n) * ((scale d n : ℂ) • matTensorPow (f j) n) =
    ((scale d n : ℂ) • matTensorPow (f j) n) * ((scale d n : ℂ) • matTensorPow (f i) n) := by
  simp only [Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg (fun x => (scale d n : ℂ) • ((scale d n : ℂ) • x)) (iid_commute f comm n i j)

/-- A finite dominating pair of lists suffices. Only matrices within each
list need to commute. No condition links their eigenbases. -/
theorem cover_harmonic {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
    (d r : ℝ) (n : ℕ) (f : I → ↥S) (g : J → ↥R)
    (cf : ∀ i j, (f i).val * (f j).val = (f j).val * (f i).val)
    (cg : ∀ i j, (g i).val * (g j).val = (g j).val * (g i).val)
    (hf : ∀ X ∈ S, matTensorPow X n ≤ ∑ i, matTensorPow (f i).val n)
    (hg : ∀ Y ∈ R, matTensorPow Y n ≤ ∑ j, matTensorPow (g j).val n) :
    ∃ (i : I) (j : J)
      (E : Blocks ((scale d n : ℂ) • matTensorPow (f i).val n))
      (F : Blocks ((scale r n : ℂ) • matTensorPow (g j).val n)),
      (∑ a, E.proj a = 1) ∧ (∑ b, F.proj b = 1) ∧
      blockLoss S R d r n ≤ 2 * Fintype.card I * Fintype.card J *
        harmonic E.wt F.wt E.proj F.proj := by
  classical
  let A := fun i => (scale d n : ℂ) • matTensorPow (f i).val n
  let B := fun j => (scale r n : ℂ) • matTensorPow (g j).val n
  obtain ⟨E,F,ep,fp,T,ht,le⟩ := harmonic_fusion A B
    (fun i => (iid_positive (hs _ (f i).property) n).smul (Complex.zero_le_real.mpr (scale_pos d n).le))
    (fun j => (iid_positive (hr _ (g j).property) n).smul (Complex.zero_le_real.mpr (scale_pos r n).le))
    (scale_commutes _ cf d n) (scale_commutes _ cg r n)
  have pu : IsPositiveFamily (blockRows S d n) := by
    rw [← left_root_psd S hs]
    exact positive_left _ _
  have pv : IsPositiveFamily (blockRows R r n) := by
    rw [← right_root_psd R hr]
    exact positive_right _ _
  have L : blockLoss S R d r n ≤ risk (∑ i, A i) (∑ j, B j) T := by
    refine Allows.loss_le pu pv (ns.image _) (nr.image _) ⟨T,ht,?_⟩
    rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩
    have l := trace_mono ht.2 (scale_cover (fun i => (f i).val) d n (hf X hX))
    have u := trace_mono ht.1 (scale_cover (fun j => (g j).val) r n (hg Y hY))
    rw [trace_mul_comm,trace_mul_comm (1-T)] at l
    rw [trace_mul_comm,trace_mul_comm T] at u
    exact add_le_add l u
  let a (p : I × J) := harmonic (E p.1).wt (F p.2).wt (E p.1).proj (F p.2).proj
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  refine ⟨p.1,p.2,E p.1,F p.2,ep _,fp _, L.trans (le.trans ?_)⟩
  calc
    _ ≤ 2 * ∑ _i : I, ∑ _j : J, a p :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hp (i,j) (Finset.mem_univ _)) (by norm_num)
    _ = 2 * Fintype.card I * Fintype.card J * a p := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

end QuantumSpectral

#print axioms QuantumSpectral.cover_harmonic
