import QuantumSpectral.OrbitOptimal

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

variable {n k l : ℕ} {U : Fin k → Matrix.unitaryGroup (Fin m) ℂ} {w : Fin k → ℝ}
    {V : Fin l → Matrix.unitaryGroup (Fin m) ℂ} {a : Fin l → ℝ}

theorem Homogeneous.reverse {p : Space m → ℂ} (hp : Homogeneous n p) (X : Space m) :
    Homogeneous n (fun Y => star (p (X * Yᴴ))) := by
  obtain ⟨W,e⟩ := (homogeneous_iff p).mp hp
  refine (homogeneous_iff _).mpr ⟨Wᴴ * matTensorPow X n,fun Y => ?_⟩
  rw [e,evalWord,evalWord,word_mul,← word_adj,← Matrix.mul_assoc,
    ← Matrix.trace_conjTranspose,conjTranspose_mul (Wᴴ * matTensorPow X n),
    conjTranspose_conjTranspose,Matrix.trace_mul_comm]

theorem average_reverse (hw : ∑ i, w i = 1) (ha : ∑ i, a i = 1)
    (hu : ExactSampling n U w) (hv : ExactSampling n V a)
    {p : Space m → ℂ} (hp : Homogeneous n p) (X : Space m) :
    ∑ i, w i * ‖p (X*(U i).val)‖^2 = ∑ j, a j * ‖p (X*(V j).valᴴ)‖^2 := by
  obtain ⟨f,_,hf⟩ := hu p hp
  obtain ⟨g,_,hg⟩ := hv _ (hp.reverse X)
  let F := fun i j => ‖p (X * ((V j).valᴴ * (U i).val))‖^2
  have row (i) : ∑ j, a j * F i j = g 1 := by
    have e := hg (U i).valᴴ
    have h : (U i).valᴴ * (U i).val = 1 := (U i).property.1
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,h,norm_star] at e
    exact e.symm
  have col (j) : ∑ i, w i * F i j = f (X*Xᴴ) := by
    have e := hf (X * (V j).valᴴ)
    have h : (V j).valᴴ * (V j).val = 1 := (V j).property.1
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc X,h,Matrix.mul_one] at e
    simpa only [Matrix.mul_assoc,F] using e.symm
  have he : f (X*Xᴴ) = g 1 := by
    calc
      _ = ∑ j, a j * ∑ i, w i * F i j := by simp only [col,← Finset.sum_mul,ha,one_mul]
      _ = ∑ i, w i * ∑ j, a j * F i j := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ = _ := by simp only [row,← Finset.sum_mul,hw,one_mul]
  rw [← hf,he]
  simpa using hg 1

theorem average_unique (hw : ∑ i, w i = 1) (ha : ∑ i, a i = 1)
    (hu : ExactSampling n U w) (hv : ExactSampling n V a)
    {p : Space m → ℂ} (hp : Homogeneous n p) (X : Space m) :
    ∑ i, w i * ‖p (X*(U i).val)‖^2 = ∑ j, a j * ‖p (X*(V j).val)‖^2 :=
  (average_reverse hw ha hu hv hp X).trans (average_reverse ha ha hv hv hp X).symm

theorem automatic_bound (hm : 0 < m) (hw : ∑ i, w i = 1) (hu : ExactSampling n U w) :
    TableEval n U w (Nat.multichoose (m^2) n) := by
  obtain ⟨_,_,_,_,_,ha,e,hv⟩ := fixed_table hm n
  intro p hp X
  rw [average_unique hw ha hu hv hp X]
  exact e p hp X

theorem cost_of_table (hm : 0 < m) (hw : ∑ i, w i = 1) (hu : ExactSampling n U w)
    {C : ℝ} (hc : 0 ≤ C) : TableEval n U w C ↔ (Nat.multichoose (m^2) n : ℝ) ≤ C := by
  constructor
  · intro h
    obtain ⟨_,_,V,a,ha,ht,_,hv⟩ := fixed_table hm n
    have hv' : TableEval n V a C := by
      intro p hp X
      rw [average_unique ht hw hv hu hp X]
      exact h _ hp _
    exact (table_lower (fun i => (ha i).le) ht hc hv' hv).2
  · intro h p hp X
    obtain ⟨f,hf,eq⟩ := hu _ hp
    apply (automatic_bound hm hw hu p hp X).trans
    apply mul_le_mul_of_nonneg_right h
    rw [← eq]
    exact hf.nonneg (posSemidef_self_mul_conjTranspose X)

end QuantumSpectral
