import QuantumSpectral.DominanceDefs
import QuantumSpectral.TensorConcat
import QuantumSpectral.TestOrder
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {I : Type} [Fintype I] {A : I → Space m} {C : Space m}
    {f : Space m → ℝ} {n : ℕ}

theorem Trial.nonneg (h : Trial m n f) {Z : Space m} (hz : Z.PosSemidef) : 0 ≤ f Z := by
  obtain ⟨T,ht,e⟩ := h
  rw [e Z hz]
  exact expectation_positive (tensor_positive hz n) ht

theorem empty_trial (m : ℕ) : Trial m 0 (fun _ => 1) := by
  refine ⟨1,PosSemidef.one,fun Z _ => ?_⟩
  change (1:ℝ) = expectation (1 : Space 1) 1
  simp [expectation]

theorem Trial.at_zero (h : Trial m 0 f) (hc : C.PosSemidef) {Z : Space m}
    (hz : Z.PosSemidef) : f C = f Z := by
  obtain ⟨T,_,e⟩ := h
  rw [e C hc,e Z hz]
  rfl

def ratios (A : I → Space m) (C : Space m) : Set (I → ℝ) :=
  {v | ∃ (n : ℕ) (f : Space m → ℝ), Trial m n f ∧ 0 < f C ∧
    ∀ i, v i = f (A i) / f C}

omit [Fintype I] in
theorem ratios_mul {x y : I → ℝ} (hx : x ∈ ratios A C) (hy : y ∈ ratios A C) :
    (fun i => x i * y i) ∈ ratios A C := by
  obtain ⟨n,f,hf,fc,fx⟩ := hx
  obtain ⟨k,g,hg,gc,gy⟩ := hy
  refine ⟨_,_,trial_mul hf hg,mul_pos fc gc,fun i => ?_⟩
  simp only [fx,gy,div_mul_div_comm]

theorem common_prior_of_max (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef)
    (h : TrialMax A C) : CommonPrior A C := by
  classical
  have unit : (ratios A C).Nonempty :=
    ⟨fun _ => 1,0,_,empty_trial m,one_pos,fun _ => (div_one _).symm⟩
  have nn (x) (hx : x ∈ ratios A C) (i : I) : 0 ≤ x i := by
    obtain ⟨n,f,hf,fc,e⟩ := hx
    rw [e]
    exact div_nonneg (hf.nonneg (ha i)) fc.le
  have lower (x) (hx : x ∈ ratios A C) : 1 ≤ ∑ i, x i := by
    have nx := nn x hx
    obtain ⟨n,f,hf,fc,e⟩ := hx
    obtain ⟨i,hi⟩ := h n f hf
    apply le_trans _ (Finset.single_le_sum (f := x) (fun j _ => nx j) (Finset.mem_univ i))
    rw [e]
    exact (one_le_div fc).mpr hi
  obtain ⟨w,hw,all⟩ := multiplicative_prior (ratios A C) unit nn
    (fun _ x _ y => ratios_mul x y) lower
  refine ⟨w,hw,?_⟩
  intro n f hf
  rcases (hf.nonneg hc).eq_or_lt with hz|pos
  · rw [← hz]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) (hf.nonneg (ha i))
  have k := all (fun i => f (A i) / f C) ⟨n,f,hf,pos,fun _ => rfl⟩
  simp only [← mul_div_assoc, ← Finset.sum_div] at k
  exact (one_le_div pos).mp k

end QuantumSpectral
