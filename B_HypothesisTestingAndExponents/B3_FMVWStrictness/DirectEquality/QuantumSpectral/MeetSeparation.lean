import QuantumSpectral.MeetData

/-! Normalize a separating homogeneous polynomial on any nonempty family
of Gram factors. Degrees are strictly positive. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter Topology
open scoped MatrixOrder ComplexOrder

variable {d : ℕ} {S T : Set (Space d)} {X B C : Space d} {ε : ℝ}

theorem meet_single_gram_sep (ne : (gramSet S).Nonempty) (hx : X ∉ hull (gramSet S))
    (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ p : Space d → ℂ, Homogeneous n p ∧
      p X = 1 ∧ ∀ Y ∈ gramSet S, ‖p Y‖ ≤ ε := by
  have no : ¬ (∀ (n : ℕ) (p : Space d → ℂ), Homogeneous n p → ∀ b : ℝ,
      (∀ Y ∈ gramSet S, ‖p Y‖ ≤ b) → ‖p X‖ ≤ b) :=
    fun k => hx (circular_hull ne gram_circular k)
  push Not at no
  obtain ⟨n,p,hp,b,bd,gt⟩ := no
  obtain ⟨Z,hz⟩ := ne
  have nz : n ≠ 0 := by
    intro hn
    have e (Y) : p 0 = p Y := by simpa only [hn,pow_zero,one_mul,zero_smul] using hp.scale 0 Y
    exact gt.not_ge ((congrArg norm ((e X).symm.trans (e Z))).le.trans (bd Z hz))
  have bp := (norm_nonneg _).trans (bd Z hz)
  have pos := bp.trans_lt gt
  let q := fun Y => p Y * (p X)⁻¹
  have hq : Homogeneous n q := hp.mul (homogeneous_const _)
  have eq : q X = 1 := mul_inv_cancel₀ (norm_pos_iff.mp pos)
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg bp pos.le)
    ((div_lt_one pos).mpr gt)
  obtain ⟨k,hk,small⟩ := ((eventually_gt_atTop (0:ℕ)).and (lim.eventually (gt_mem_nhds he))).exists
  refine ⟨n*k,Nat.mul_pos (Nat.pos_of_ne_zero nz) hk,_,hq.pow k,?_,?_⟩
  · rw [eq,one_pow]
  intro Y hy
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) ?_ k).trans small.le
  unfold q
  rw [norm_mul,norm_inv,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (bd Y hy) pos.le

theorem meet_gram_pair (ns : (gramSet S).Nonempty) (nt : (gramSet T).Nonempty)
    (xs : X ∉ hull (gramSet S)) (xt : X ∉ hull (gramSet T)) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ p q : Space d → ℂ, Homogeneous n p ∧ Homogeneous n q ∧
      p X = 1 ∧ q X = 1 ∧ (∀ Y ∈ gramSet S, ‖p Y‖ ≤ ε) ∧ (∀ Y ∈ gramSet T, ‖q Y‖ ≤ ε) := by
  have h0 := lt_min he (show (0:ℝ) < 1 from zero_lt_one)
  obtain ⟨n,hn,p,hp,px,ps⟩ := meet_single_gram_sep ns xs h0
  obtain ⟨m,hm,q,hq,qx,qt⟩ := meet_single_gram_sep nt xt h0
  refine ⟨n*m,Nat.mul_pos hn hm,_,fun Y => q Y ^ n,hp.pow m,?_,?_,?_,?_,?_⟩
  · rw [Nat.mul_comm]
    exact hq.pow n
  · rw [px,one_pow]
  · simp only [qx,one_pow]
  · intro Y hy
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (le_min_iff.mp (ps Y hy)).2 hm.ne').trans
      (le_min_iff.mp (ps Y hy)).1
  · intro Y hy
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (le_min_iff.mp (qt Y hy)).2 hn.ne').trans
      (le_min_iff.mp (qt Y hy)).1

theorem singleSet_nonempty (pb : B.PosSemidef) : (singleSet B).Nonempty :=
  ⟨0,B,Or.inr rfl,by simpa using pb.nonneg⟩

theorem singleSet_compact (pb : B.PosSemidef) : IsCompact (singleSet B) := by
  refine compact_grams ((flat_space_compact d).union isCompact_singleton) ?_
  rintro Y (hy|rfl)
  · exact hy.1
  · exact pb

theorem meet_separate (pb : B.PosSemidef) (pc : C.PosSemidef) (xb : X ∉ hull (singleSet B))
    (xc : X ∉ hull (singleSet C)) {ε : ℝ} (e : 0 < ε) :
    ∃ (n : ℕ) (p q : Space d → ℂ), Homogeneous n p ∧ Homogeneous n q ∧
      p X = 1 ∧ q X = 1 ∧ (∀ Y ∈ singleSet B, ‖p Y‖ ≤ ε) ∧
      (∀ Y ∈ singleSet C, ‖q Y‖ ≤ ε) := by
  obtain ⟨n,_,p,q,u⟩ := meet_gram_pair (singleSet_nonempty pb) (singleSet_nonempty pc) xb xc e
  exact ⟨n,p,q,u⟩

end QuantumSpectral

#print axioms QuantumSpectral.meet_single_gram_sep
#print axioms QuantumSpectral.meet_gram_pair

#print axioms QuantumSpectral.singleSet_nonempty
#print axioms QuantumSpectral.singleSet_compact
#print axioms QuantumSpectral.meet_separate
