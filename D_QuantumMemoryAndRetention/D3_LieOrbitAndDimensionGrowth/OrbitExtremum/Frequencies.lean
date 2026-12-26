import Pairing
noncomputable section
namespace LieMemory
open Matrix Module
open scoped ComplexOrder MatrixOrder

theorem spectral_count {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : End ℂ E} (sym : T.IsSymmetric)
    (pair : ∀ r : ℝ, finrank ℂ (T.eigenspace (r : ℂ)) = finrank ℂ (T.eigenspace ((-r : ℝ) : ℂ)))
    {n : ℕ} (hn : finrank ℂ E = n) :
    ∃ (b : Basis (Fin n) ℂ E) (ω : Fin n → ℝ), Monotone ω ∧
      (∀ i, T (b i) = (ω i : ℂ) • b i) ∧
      2 * Fintype.card {i // ω i < 0} = finrank ℂ (LinearMap.range T) := by
  let w := sym.eigenvalues hn
  have count (r : ℝ) : (Finset.univ.filter fun i => w i = r).card =
      finrank ℂ (T.eigenspace (r : ℂ)) := by
    calc
      _ = (Finset.univ.filter fun i => (w i : ℂ) = (r : ℂ)).card := by simp only [Complex.ofReal_inj]
      _ = _ := sym.card_filter_eigenvalues_eq hn (r : ℂ)
  have paired := opposite_counts w (fun r => by rw [count,count,pair r])
  have zero := count 0
  rw [Complex.ofReal_zero,Module.End.eigenspace_zero] at zero
  have two := rank_by_sign w paired (k := finrank ℂ (LinearMap.range T))
    (by rw [zero,T.finrank_range_add_finrank_ker,hn])
  refine ⟨(sym.eigenvectorBasis hn).toBasis.reindex Fin.revPerm,w ∘ Fin.revPerm,
    fun i j ij => sym.eigenvalues_antitone hn (Fin.rev_le_rev.mpr ij),?_,?_⟩
  · intro i
    rw [Basis.reindex_apply]
    exact sym.apply_eigenvectorBasis hn i.rev
  · have e : {i // (w ∘ Fin.revPerm) i < 0} ≃ {i // w i < 0} :=
      Equiv.subtypeEquiv Fin.revPerm (fun i => Iff.rfl)
    rw [Fintype.card_congr e,two]

variable {d : ℕ} {V : Submodule ℝ (Space d)} {Z : Space d}

theorem trace_symmetric (hz : Z.IsHermitian) (X Y : Space d) :
    (Y * 1 * (commutator Z X)ᴴ).trace = ((commutator Z Y) * 1 * Xᴴ).trace := by
  change (Y * 1 * (Z*X-X*Z)ᴴ).trace = ((Z*Y-Y*Z) * 1 * Xᴴ).trace
  rw [Matrix.mul_one,Matrix.mul_one,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
      hz.eq,Matrix.mul_sub,Matrix.sub_mul,trace_sub,trace_sub,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle Y Xᴴ Z]

set_option maxHeartbeats 1400000 in
theorem real_frequencies (hh : V ≤ hermitianPart d) (cl : ClosedUnderAction V) (hz : Z ∈ V) :
    ∃ (b : Basis (Fin (finrank ℝ V)) ℂ (complexForm V)) (ω : Fin (finrank ℝ V) → ℝ), Monotone ω ∧
      (∀ i, Z * (b i : Space d) - (b i : Space d) * Z = (ω i : ℂ) • (b i : Space d)) ∧
      2 * Fintype.card {i // ω i < 0} = degree V Z := by
  let _ : NormedAddCommGroup (Space d) := toMatrixNormedAddCommGroup (Fin d) 1 PosDef.one
  let _ : InnerProductSpace ℂ (Space d) := toMatrixInnerProductSpace (Fin d) 1 PosSemidef.one
  have sym : (restrictedAd cl hz).IsSymmetric := by
    intro x y
    exact trace_symmetric (hh hz) x y
  obtain ⟨b,w,mono,act,count⟩ := spectral_count sym (opposite_dimensions hh cl hz)
    (complex_dimension hh)
  refine ⟨b,w,mono,fun i => ?_,count.trans (complex_rank hh cl hz)⟩
  exact congrArg Subtype.val (act i)

theorem split_zero_mode (hh : V ≤ hermitianPart d) (cl : ClosedUnderAction V) (hz : Z ∈ V)
    {M : Space d} (hm : M ∈ complexForm V) (h : Commute Z M) :
    ∃ X ∈ V, ∃ Y ∈ V, Commute Z X ∧ Commute Z Y ∧ M = X + Complex.I • Y := by
  obtain ⟨x,hx,y,hy,rfl⟩ := split_parts hm
  have e := (vanishing_action _ _).mpr h
  rw [map_add] at e
  have eq : action Z (Complex.I • y) = Complex.I • action Z y := by
    change Complex.I • (Z*(Complex.I • y)-(Complex.I • y)*Z) = Complex.I • Complex.I • (Z*y-y*Z)
    rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
  rw [eq] at e
  let xy : V × V := (⟨action Z x,cl Z hz x hx⟩,⟨action Z y,cl Z hz y hy⟩)
  have zero : xy = 0 := (assemble_bijective hh).1 (by rw [map_zero]; exact Subtype.ext e)
  refine ⟨x,hx,y,hy,(vanishing_action _ _).mp ?_,(vanishing_action _ _).mp ?_,rfl⟩
  · exact congrArg (fun u : V × V => u.1.val) zero
  · exact congrArg (fun u : V × V => u.2.val) zero

theorem zero_modes_commute (hh : V ≤ hermitianPart d) (cl : ClosedUnderAction V)
    (hz : Z ∈ V) (hm : degree V Z = peak V) {X Y : Space d}
    (hx : X ∈ complexForm V) (hy : Y ∈ complexForm V) (zx : Commute Z X) (zy : Commute Z Y) :
    Commute X Y := by
  obtain ⟨a,ha,b,hb,za,zb,rfl⟩ := split_zero_mode hh cl hz hx zx
  obtain ⟨c,hc,e,he,zc,ze,rfl⟩ := split_zero_mode hh cl hz hy zy
  exact ((maximal_centralizer_abelian cl hh hz hm ha hc za zc).add_right
    ((maximal_centralizer_abelian cl hh hz hm ha he za ze).smul_right _)).add_left
    (((maximal_centralizer_abelian cl hh hz hm hb hc zb zc).add_right
    ((maximal_centralizer_abelian cl hh hz hm hb he zb ze).smul_right _)).smul_left _)

theorem frequency_basis {h : ℕ} (X : Fin h → Space d) (a : Fin h) :
    let G := hull (generators X a)
    ∃ Z ∈ G, degree G Z = peak G ∧
    ∃ (b : Basis (Fin (finrank ℝ G)) ℂ (complexForm G)) (ω : Fin (finrank ℝ G) → ℝ),
      Monotone ω ∧
      (∀ i, Z * (b i : Space d) - (b i : Space d) * Z = (ω i : ℂ) • (b i : Space d)) ∧
      (∀ i, ω i = 0 → ∀ j, ω j = 0 → Commute (b i : Space d) (b j : Space d)) ∧
      Fintype.card {i // ω i < 0} = exponent X a := by
  let G := hull (generators X a)
  have hh := generated_hermitian X a
  have cl := hull_closed (generators X a)
  obtain ⟨Z,hz,hm⟩ := attained G
  obtain ⟨b,ω,mono,fr,cnt⟩ := real_frequencies hh cl hz
  have ze (i : Fin (finrank ℝ G)) (hi : ω i = 0) : Commute Z (b i : Space d) := by
    have h := fr i
    rw [hi,Complex.ofReal_zero,zero_smul] at h
    exact sub_eq_zero.mp h
  refine ⟨Z,hz,hm,b,ω,mono,fr,fun i hi j hj =>
    zero_modes_commute hh cl hz hm (b i).property (b j).property (ze i hi) (ze j hj),?_⟩
  exact Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    (cnt.trans (hm.trans (exact_exponent X a)))

end LieMemory
