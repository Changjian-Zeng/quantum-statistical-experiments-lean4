import QuantumSpectral.Chart

noncomputable section
namespace QuantumSpectral
open Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {E : Set (Space m)} {X Y : Space m}

/-- A compact set and one extra point have no other new hull points. -/
theorem hull_erase_point (ce : IsCompact E) (hx : X ∈ hull (insert Y E)) (hne : X ≠ Y) :
    X ∈ hull E := by
  have nd : ∃ i j, X i j ≠ Y i j := by
    by_contra! h
    exact hne (Matrix.ext h)
  obtain ⟨i,j,d⟩ := nd
  let q := fun Z : Space m => Z i j - Y i j
  have pq : Poly q := (Poly.entry i j).sub (Poly.const _)
  have pc : 0 < ‖q X‖ := norm_pos_iff.mpr (sub_ne_zero.mpr d)
  have zy : q Y = 0 := sub_self _
  have ne : E.Nonempty := by
    by_contra h
    apply pc.not_ge
    apply hx q pq
    rintro Z (rfl|hz)
    · rw [zy,norm_zero]
    · exact (h ⟨Z,hz⟩).elim
  obtain ⟨U,hu,top⟩ := ce.exists_isMaxOn ne pq.cont.norm.continuousOn
  intro f pf b hb
  by_contra! gt
  have pos := lt_of_le_of_lt (norm_nonneg _) ((hb U hu).trans_lt gt)
  have bp := (norm_nonneg _).trans (hb U hu)
  let p (Z : Space m) := f Z * (f X)⁻¹
  have pp : Poly p := pf.mul (Poly.const _)
  have ppn (n : ℕ) : Poly (fun Z => p Z ^ n) := by
    induction n with
    | zero => simpa using (Poly.const (m := m) 1)
    | succ k ih => simpa only [pow_succ] using ih.mul pp
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg bp pos.le)
    ((div_lt_one pos).mpr gt)).const_mul ‖q U‖
  rw [mul_zero] at lim
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds pc)).exists
  apply hn.not_ge
  have px : p X = 1 := mul_inv_cancel₀ (norm_pos_iff.mp pos)
  have h := hx _ (pq.mul (ppn n)) (‖q U‖ * (b / ‖f X‖) ^ n) (by
    rintro Z (rfl|hz)
    · rw [zy,zero_mul,norm_zero]
      positivity
    · rw [norm_mul,norm_pow]
      have l : ‖p Z‖ ≤ b / ‖f X‖ := by
        unfold p
        rw [norm_mul,norm_inv,← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (hb Z hz) pos.le
      exact mul_le_mul (top hz) (pow_le_pow_left₀ (norm_nonneg _) l _) (by positivity)
        (norm_nonneg _))
  simpa only [px,one_pow,mul_one] using h

def firstCorner (m : ℕ) : Space (m+1) :=
  diagonal fun i => if i = 0 then 1 else 0

theorem firstCorner_spec (m : ℕ) : Corner (firstCorner m) := by
  constructor
  · ext i j
    by_cases e : i = j
    · subst j
      simp [firstCorner]
    · simp [firstCorner,e,Ne.symm e]
  · rw [firstCorner,diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  · simp [firstCorner,trace_diagonal]

def columnEncode (z : Fin m → ℂ) : Space (m+1) :=
  Matrix.of fun i j => if j = 0 then Fin.cases 0 z i else 0

theorem columnEncode_succ (z : Fin m → ℂ) (i : Fin m) :
    columnEncode z i.succ 0 = z i := by
  simp [columnEncode]

theorem columnEncode_continuous (m : ℕ) : Continuous (@columnEncode m) := by
  apply continuous_matrix
  intro i j
  by_cases hj : j = 0
  · subst j
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa [columnEncode] using (continuous_const (X := Fin m → ℂ) (y := (0:ℂ)))
    · simpa only [columnEncode_succ] using continuous_apply k
  · simp [columnEncode,hj]
    exact continuous_const

theorem columnEncode_trace (z : Fin m → ℂ) :
    (columnEncode z * (columnEncode z)ᴴ).trace = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, columnEncode, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

private theorem subunit_gram (s : Corner (firstCorner m)) {Z : Space (m+1)}
    (pz : firstCorner m * Z = 0) {t : ℝ} (ht : t ≤ 1)
    (tz : (Z * Zᴴ).trace = (t:ℂ)) :
    Z * Zᴴ ≤ 1 - firstCorner m := by
  let P := firstCorner m
  have hp : P.PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose P
    change (firstCorner m * (firstCorner m)ᴴ).PosSemidef at h
    rwa [s.star,s.idem] at h
  have pad := hp.smul (sub_nonneg.mpr ht)
  have h := state_effect ((posSemidef_self_mul_conjTranspose Z).add pad) (by
    rw [trace_add,tz,trace_smul,show P.trace = 1 from s.tr,Complex.real_smul]
    push_cast
    ring)
  have lo : Z * Zᴴ ≤ 1 := (le_add_of_nonneg_right pad.nonneg).trans (Matrix.le_iff.mpr h.2)
  have c := (Matrix.le_iff.mp lo).mul_mul_conjTranspose_same (1 - firstCorner m)
  have l : (1 - firstCorner m) * Z = Z := by rw [Matrix.sub_mul,Matrix.one_mul,pz,sub_zero]
  have b : (1 - firstCorner m) * (1 - firstCorner m) = 1 - firstCorner m := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,s.idem,sub_self,sub_zero]
  have r : Zᴴ * (1 - firstCorner m)ᴴ = Zᴴ := by rw [← conjTranspose_mul,l]
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,l,Matrix.sub_mul,Matrix.mul_assoc Z,
    r,conjTranspose_sub,conjTranspose_one,s.star,b] at c
  exact Matrix.le_iff.mpr c

theorem columnEncode_mem {z : Fin m → ℂ} (hz : ∑ i, ‖z i‖ ^ 2 ≤ 1) :
    columnEncode z ∈ columnBall (firstCorner m) := by
  have l : firstCorner m * columnEncode z = 0 := by
    ext i j
    by_cases hi : i = 0 <;> simp [firstCorner,diagonal_mul,columnEncode,hi]
  refine ⟨l,?_,subunit_gram (firstCorner_spec m) l hz (columnEncode_trace z)⟩
  ext i j
  by_cases hj : j = 0 <;> simp [firstCorner,mul_diagonal,columnEncode,hj]

end QuantumSpectral

#print axioms QuantumSpectral.hull_erase_point
#print axioms QuantumSpectral.firstCorner
#print axioms QuantumSpectral.firstCorner_spec
#print axioms QuantumSpectral.columnEncode
#print axioms QuantumSpectral.columnEncode_succ
#print axioms QuantumSpectral.columnEncode_continuous
#print axioms QuantumSpectral.columnEncode_trace
#print axioms QuantumSpectral.columnEncode_mem
