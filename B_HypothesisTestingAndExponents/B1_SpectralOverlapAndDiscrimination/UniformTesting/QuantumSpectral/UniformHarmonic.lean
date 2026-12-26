import QuantumSpectral.Harmonic
import QuantumSpectral.Common
import QuantumSpectral.Weighted
import QuantumSpectral.PathSpace

/-! Fusion with harmonic rather than minimum overlap. Completeness of each
common resolution is obtained by including the identity before refinement. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {I J : Type} [Fintype I] [Fintype J]

theorem harmonic_sum_sum (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    (∑ i, a i) * (∑ j, b j) / ((∑ i, a i) + (∑ j, b j)) ≤
      ∑ i, ∑ j, a i * b j / (a i + b j) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rcases (add_nonneg (ha i) (hb j)).eq_or_lt with e|h
  · have z : a i = 0 := by linarith only [e,ha i,hb j]
    simp [z]
  exact div_le_div_of_nonneg_left (mul_nonneg (ha i) (hb j)) h
    (add_le_add (Finset.single_le_sum (fun k _ => ha k) (Finset.mem_univ i))
      (Finset.single_le_sum (fun k _ => hb k) (Finset.mem_univ j)))

private theorem complete_pieces (X : I → Space m)
    (hx : ∀ i, (X i).PosSemidef) (cx : ∀ i j, X i * X j = X j * X i) :
    ∃ (k : ℕ) (a : I → Fin k → ℝ) (P : Fin k → Space m),
      (∀ i t, 0 ≤ a i t) ∧ (∀ t, Proj (P t)) ∧
      (∀ t u, t ≠ u → P t * P u = 0) ∧ (∑ t, P t) = 1 ∧ (∀ i, X i = synth (a i) P) := by
  classical
  let W : Option I → Space m := fun i => i.elim 1 X
  have hw : ∀ i, (W i).PosSemidef := by
    rintro (_|i)
    · exact PosSemidef.one
    · exact hx i
  have cw : ∀ i j, W i * W j = W j * W i := by
    rintro (_|i) (_|j) <;> simp [W,cx]
  obtain ⟨k,a,P,ha,hp,op,e⟩ := common_pieces W hw cw
  refine ⟨k,fun i => a (some i),P,fun i => ha (some i),hp,op,?_,fun i => e (some i)⟩
  have p (i) : P i * (∑ j, P j) = P i := by
    rw [Matrix.mul_sum,Finset.sum_eq_single i]
    · exact (hp i).2
    · exact fun j _ ne => op i j ne.symm
    · simp
  have one : (1 : Space m) = synth (a none) P := e none
  calc
    _ = 1 * (∑ j, P j) := (Matrix.one_mul _).symm
    _ = 1 := by
      rw [one]
      simp only [synth,Matrix.sum_mul,Matrix.smul_mul,p]

private theorem merged_pieces {K : Type} [Fintype K]
    (X : I → Space m) (a : I → K → ℝ) (P : K → Space m)
    (e : ∀ i, X i = synth (a i) P) :
    (∑ i, X i) = synth (fun k => ∑ i, a i k) P := by
  simp_rw [e]
  simp only [synth, Complex.ofReal_sum, Finset.sum_smul]
  exact Finset.sum_comm


theorem harmonic_collect {K L : Type} [Fintype K] [Fintype L]
    (a : I → K → ℝ) (b : J → L → ℝ) (P : K → Space m) (Q : L → Space m)
    (ha : ∀ i k, 0 ≤ a i k) (hb : ∀ j l, 0 ≤ b j l)
    (hp : ∀ k, Proj (P k)) (hq : ∀ l, Proj (Q l)) :
    harmonic (fun k => ∑ i, a i k) (fun l => ∑ j, b j l) P Q ≤
      ∑ i, ∑ j, harmonic (a i) (b j) P Q := by
  let z (u : K × L) (v : I × J) :=
    a v.1 u.1 * b v.2 u.2 / (a v.1 u.1 + b v.2 u.2) * (P u.1 * Q u.2).trace.re
  calc
    _ ≤ ∑ u, ∑ v, z u v := by
      rw [Fintype.sum_prod_type,harmonic]
      refine Finset.sum_le_sum fun k _ => ?_
      refine Finset.sum_le_sum fun l _ => ?_
      have pos : 0 ≤ (P k * Q l).trace.re := by
        apply trace_pos (hp k)
        have q := posSemidef_conjTranspose_mul_self (Q l)
        rwa [(hq l).1,(hq l).2] at q
      rw [Fintype.sum_prod_type]
      simpa only [Finset.sum_mul,z] using mul_le_mul_of_nonneg_right
        (harmonic_sum_sum (fun i => a i k) (fun j => b j l) (fun i => ha i k)
          (fun j => hb j l)) pos
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type,z,harmonic]

/-- One effect for both sums. The same complete resolutions apply to every
pair, so a single large overlap can subsequently be repeated. -/
theorem harmonic_fusion (X : I → Space m) (Y : J → Space m)
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
    (cx : ∀ i j, X i * X j = X j * X i) (cy : ∀ i j, Y i * Y j = Y j * Y i) :
    ∃ (E : ∀ i, Blocks (X i)) (F : ∀ j, Blocks (Y j)),
      (∀ i, ∑ k, (E i).proj k = 1) ∧ (∀ j, ∑ k, (F j).proj k = 1) ∧
      ∃ T, Eff T ∧ risk (∑ i, X i) (∑ j, Y j) T ≤
        2 * ∑ i, ∑ j, harmonic (E i).wt (F j).wt (E i).proj (F j).proj := by
  obtain ⟨k,a,P,ha,hp,op,sp,ex⟩ := complete_pieces X hx cx
  obtain ⟨l,b,Q,hb,hq,oq,sq,ey⟩ := complete_pieces Y hy cy
  obtain ⟨T,_,he,_,_,h,_⟩ := harmonic_test (fun u => ∑ i, a i u) (fun v => ∑ j, b j v)
    P Q (fun u => Finset.sum_nonneg fun i _ => ha i u)
    (fun v => Finset.sum_nonneg fun j _ => hb j v) hp hq op oq sp sq
  refine ⟨fun i => ⟨k,a i,P,ha i,hp,op,ex i⟩,fun j => ⟨l,b j,Q,hb j,hq,oq,ey j⟩,
    fun _ => sp,fun _ => sq,T,he,?_⟩
  rw [merged_pieces X a P ex,merged_pieces Y b Q ey]
  exact h.trans (mul_le_mul_of_nonneg_left (harmonic_collect a b P Q ha hb hp hq)
    (by norm_num))

end QuantumSpectral

#print axioms QuantumSpectral.harmonic_sum_sum
#print axioms QuantumSpectral.harmonic_collect
#print axioms QuantumSpectral.harmonic_fusion
