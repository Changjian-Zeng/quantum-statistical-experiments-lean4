import DirectSupportDefs
import QuantumSpectral.DomainCompact
import QuantumSpectral.PolynomialLoss

/-! Uniformity in the degree along a single path, using a local polynomial multiplier. -/
namespace QuantumSpectral
open Matrix Set Filter
open scoped Topology
variable {m : ℕ} {A B : Set (Space m)} {a : ℝ} {X Y Z : Space m}

private def Controlled (A B : Set (Space m)) (a : ℝ) (X Y : Space m) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (b : ℝ), 0 ≤ b → ∀ f g : Space m → ℂ,
    Poly f → (∀ W, f W + g W = W.trace ^ n) →
    (∀ W ∈ A, ‖f W‖ ≤ b) → (∀ W ∈ B, ‖g W‖ ≤ b) →
    ‖f ((a : ℂ) • X) - f ((a : ℂ) • Y)‖ ≤ C * b

private theorem Controlled.symm (h : Controlled A B a X Y) : Controlled A B a Y X := by
  obtain ⟨C, hc, est⟩ := h
  refine ⟨C, hc, fun n b hb f g hf sum l r => ?_⟩
  rw [norm_sub_rev]
  exact est n b hb f g hf sum l r

private theorem Controlled.trans (h : Controlled A B a X Y) (k : Controlled A B a Y Z) :
    Controlled A B a X Z := by
  obtain ⟨C, hc, first⟩ := h
  obtain ⟨D, hd, second⟩ := k
  refine ⟨C + D, add_nonneg hc hd, fun n b hb f g hf sum l r => ?_⟩
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f ((a : ℂ) • Y)) _).trans
    (add_le_add (first n b hb f g hf sum l r) (second n b hb f g hf sum l r))

private theorem nearby_control (compact : IsCompact (A ∪ B)) (shift : LocalShift A B a)
    (X : Space m) : ∀ᶠ Y in 𝓝 X, Y ∈ hull (A ∪ B) → X.trace = Y.trace →
      Controlled A B a X Y := by
  filter_upwards [shift X] with Y near
  intro hY he
  obtain ⟨u, hu, nonzero, move⟩ := near
  obtain ⟨M, upper⟩ := compact.exists_bound_of_continuousOn hu.cont.continuousOn
  have pos : 0 < ‖u Y‖ := norm_pos_iff.mpr nonzero
  refine ⟨|M| * 2 / ‖u Y‖, by positivity, fun n b hb f g hf sum l r => ?_⟩
  let D := (a : ℂ) • (X - Y)
  have zero : D.trace = 0 := by unfold D; rw [trace_smul, trace_sub, he, sub_self, smul_zero]
  have bound (W : Space m) (hW : W ∈ A ∪ B) :
      ‖u W * (f ((a : ℂ) • W + D) - f ((a : ℂ) • W + 0))‖ ≤ |M| * (2 * b) := by
    by_cases h : u W = 0
    · rw [h, zero_mul, norm_zero]
      positivity
    rw [norm_mul]
    apply mul_le_mul ((upper W hW).trans (le_abs_self M)) _ (norm_nonneg _) (abs_nonneg M)
    have j := move W h 1 ⟨zero_le_one, le_rfl⟩
    have k := move W h 0 ⟨le_rfl, zero_le_one⟩
    rw [Complex.ofReal_one, one_smul] at j
    rw [Complex.ofReal_zero, zero_smul] at k
    rw [two_mul]
    rcases hW with hW | hW
    · exact (norm_sub_le _ _).trans (add_le_add (l _ (j.1 hW)) (l _ (k.1 hW)))
    have eq : f ((a : ℂ) • W + D) - f ((a : ℂ) • W + 0) =
        g ((a : ℂ) • W + 0) - g ((a : ℂ) • W + D) := by
      rw [sub_eq_sub_iff_add_eq_add, sum, add_comm (g _), sum, trace_add, zero, add_zero, add_zero]
    rw [eq]
    exact (norm_sub_le _ _).trans (add_le_add (r _ (k.2 hW)) (r _ (j.2 hW)))
  have h := hY _ (hu.mul ((hf.affine a D).sub (hf.affine a 0))) _ bound
  have eq : (a : ℂ) • Y + D = (a : ℂ) • X := by
    unfold D
    rw [smul_sub, add_comm, sub_add_cancel]
  rw [norm_mul, eq, add_zero] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ pos, mul_comm _ ‖u Y‖, mul_assoc]
  exact h

private theorem path_control (compact : IsCompact (A ∪ B)) (shift : LocalShift A B a)
    {t : ℝ} (γ : Path X Y) (path : ∀ s, γ s ∈ hull (A ∪ B) ∧ (γ s).trace = (t : ℂ)) :
    Controlled A B a (γ 1) (γ 0) := by
  let U : Set unitInterval := {s | Controlled A B a (γ s) (γ 0)}
  have near (s : unitInterval) : ∀ᶠ v in 𝓝 s, Controlled A B a (γ s) (γ v) :=
    ((γ.continuous.continuousAt (x := s)).tendsto.eventually
      (nearby_control compact shift (γ s))).mono fun v h =>
        h (path v).1 ((path s).2.trans (path v).2.symm)
  have start : (0 : unitInterval) ∈ U := ⟨0, le_rfl, by intros; simp⟩
  have both : IsClopen U := by
    refine ⟨isOpen_compl_iff.mp ?_, ?_⟩
    · exact isOpen_iff_mem_nhds.mpr fun s hs =>
        (near s).mono fun v link hv => hs (link.trans hv)
    · exact isOpen_iff_mem_nhds.mpr fun s hs =>
        (near s).mono fun v link => link.symm.trans hs
  have all : U = univ := both.eq_univ ⟨0, start⟩
  have finish : (1 : unitInterval) ∈ U := all.symm ▸ mem_univ _
  exact finish

theorem finite_path_lower {S R : Set (Space m)} (ks : IsCompact S) (kr : IsCompact R)
    {a t : ℝ} (ha : 0 < a) (ha' : a < 1)
    (shift : LocalShift (leftDomain S) (rightDomain R) a)
    (p : SlicePath (leftDomain S) (rightDomain R) t) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ b : ℝ, 0 ≤ b →
      Decomposes (leftDomain S) (rightDomain R) n b → (a * t)^n ≤ C * b := by
  obtain ⟨x, hx, y, hy, γ, path⟩ := p
  obtain ⟨C, hc, est⟩ := path_control ((left_compact ks).union (right_compact kr)) shift γ path
  have small : ‖(a : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]; exact ha'.le
  have l : Thick (leftDomain S) a {0} := by
    rintro Z hz D (rfl : D = 0)
    rw [add_zero]
    exact left_smul small hz
  have r : Thick (rightDomain R) a {0} := by
    rintro Z hz D (rfl : D = 0)
    rw [add_zero]
    exact right_smul small hz
  refine ⟨C + 2, by positivity, fun n b hb h => ?_⟩
  obtain ⟨f, hf, cf, cg⟩ := h
  let g (Z : Space m) := Z.trace ^ n - f Z
  have sum (Z : Space m) : f Z + g Z = Z.trace ^ n := add_sub_cancel _ _
  rw [add_mul]
  exact (endpoint_bound γ hx hy (fun s => (path s).2) ht ha.le l r (mem_singleton _)
    sum cf cg).trans (add_le_add_left (est n b hb f g hf.poly sum cf cg) _)

end QuantumSpectral

