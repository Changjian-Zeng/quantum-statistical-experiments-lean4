import QuantumSpectral.PolynomialLoss
import QuantumSpectral.SliceAlgebra

/-! From finite-block decompositions to quantitative separation on a trace slice. -/
noncomputable section
namespace QuantumSpectral
open Matrix Filter Finset
open scoped Topology
variable {m : ℕ}

/-- `BoundedSplit` with the uniform norm bound recorded. -/
def SplitCost (A B : Set (Space m)) (t C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ f : Space m → ℂ, Poly f ∧
    (∀ Z ∈ A, ‖f Z‖ ≤ C) ∧ (∀ Z ∈ B, ‖1-f Z‖ ≤ C) ∧
    (∀ Z ∈ A, Z.trace = (t:ℂ) → ‖f Z‖ ≤ ε) ∧
    (∀ Z ∈ B, Z.trace = (t:ℂ) → ‖1-f Z‖ ≤ ε)

private def joinTerms (z : ℂ) (N : ℕ) (u : ℕ → ℂ) : ℂ :=
  (1-z) * (∑ j ∈ range N, u j) + u N

private theorem joinTerms_compl (z : ℂ) (N : ℕ) (u : ℕ → ℂ) :
    1 - joinTerms z N u = joinTerms z N (fun j => z^j - u j) := by
  have h : (1-z) * (∑ j ∈ range N, z^j) + z^N = 1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, pow_succ]
      linear_combination ih
  unfold joinTerms
  rw [sum_sub_distrib]
  linear_combination -h

private theorem joinTerms_norm {z : ℂ} {N : ℕ} {u : ℕ → ℂ} {a : ℕ → ℝ} {L D : ℝ}
    (hz : ‖z‖ ≤ L) (hu : ∀ j, ‖u j‖ ≤ a j)
    (ha : ∑ j ∈ range (N+1), a j ≤ D) :
    ‖joinTerms z N u‖ ≤ (1+L)*D := by
  have hL := (norm_nonneg _).trans hz
  have ht : ‖1-z‖ ≤ 1+L := by
    simpa using (norm_sub_le (1:ℂ) z).trans (add_le_add le_rfl hz)
  have hs : ‖∑ j ∈ range N, u j‖ ≤ ∑ j ∈ range N, a j :=
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => hu j)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (mul_le_mul ht hs (norm_nonneg _) (by positivity)) (hu N)).trans ?_
  rw [sum_range_succ] at ha
  have hN := (norm_nonneg _).trans (hu N)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 1+L))
  rw [mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left hN (by linarith))

private theorem joinTerms_poly {t : ℝ} (N : ℕ) (f : ℕ → Space m → ℂ)
    (hf : ∀ j, Poly (f j)) :
    Poly (fun Z : Space m => joinTerms (Z.trace/(t:ℂ)) N (fun j => f j Z / (t:ℂ)^j)) := by
  have tr : Poly (fun Z : Space m => Z.trace) :=
    poly_sum Finset.univ (fun Z i => Z i i) (fun i => Poly.entry i i)
  have p (j) : Poly (fun Z => f j Z / (t:ℂ)^j) := by
    simp only [div_eq_mul_inv]
    exact (hf j).mul (.const _)
  have r : Poly (fun Z : Space m => Z.trace/(t:ℂ)) := by
    simp only [div_eq_mul_inv]
    exact tr.mul (.const _)
  exact (((Poly.const 1).sub r).mul
    (poly_sum (range N) (fun Z j => f j Z / (t:ℂ)^j) p)).add (p N)

/-- A single separator of radial polynomial degree at most N. -/
def DegreeSplit (A B : Set (Space m)) (t C ε : ℝ) (N : ℕ) : Prop :=
  ∃ f : Space m → ℂ, Poly f ∧
    (∀ Z ∈ A, ‖f Z‖ ≤ C) ∧ (∀ Z ∈ B, ‖1-f Z‖ ≤ C) ∧
    (∀ Z ∈ A, Z.trace = (t:ℂ) → ‖f Z‖ ≤ ε) ∧
    (∀ Z ∈ B, Z.trace = (t:ℂ) → ‖1-f Z‖ ≤ ε) ∧
    ∀ Z : Space m, ∃ u : ℕ → ℂ, ∀ z : ℂ,
      f (z • Z) = ∑ j ∈ Finset.range (N+1), z^j * u j

theorem DegreeSplit.relax {A B : Set (Space m)} {t C ε C' ε' : ℝ} {N : ℕ}
    (h : DegreeSplit A B t C ε N) (hc : C ≤ C') (he : ε ≤ ε') :
    DegreeSplit A B t C' ε' N := by
  obtain ⟨f,hf,l,r,ll,rr,degree⟩ := h
  exact ⟨f,hf,fun Z hz => (l Z hz).trans hc,fun Z hz => (r Z hz).trans hc,
    fun Z hz htr => (ll Z hz htr).trans he,fun Z hz htr => (rr Z hz htr).trans he,degree⟩

private def joinCoeff (p : ℂ) (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => u 0
  | j+1 => u (j+1) - p*u j

private theorem joinTerms_scale (z p : ℂ) (u : ℕ → ℂ) (N : ℕ) :
    joinTerms (z*p) N (fun j => z^j * u j) =
      ∑ j ∈ range (N+1), z^j * joinCoeff p u j := by
  induction N with
  | zero => simp [joinTerms,joinCoeff]
  | succ N ih =>
    rw [sum_range_succ, ← ih]
    unfold joinTerms
    rw [sum_range_succ,joinCoeff,pow_succ]
    ring

/-- Finite truncation. The residual on the slice is the last normalized term
on each side, and multiplication by the trace raises degree at most N−1 to N. -/
theorem degreeSplit_of_decomposes {A B : Set (Space m)} {t M D : ℝ} {b : ℕ → ℝ}
    (ht : 0 < t) (_hm : 0 ≤ M) (top : ∀ Z ∈ A ∪ B, ‖Z.trace‖ ≤ M)
    (dec : ∀ n, Decomposes A B n (b n)) (N : ℕ)
    (bound : ∑ j ∈ Finset.range (N+1), b j / t^j ≤ D) :
    DegreeSplit A B t ((1 + M/t)*D) (b N/t^N) N := by
  unfold Decomposes at dec
  choose f hf using dec
  let u (Z : Space m) (j : ℕ) := f j Z / (t:ℂ)^j
  let v (Z : Space m) (j : ℕ) := (Z.trace/(t:ℂ))^j - u Z j
  have left (Z) (hZ : Z ∈ A) (j) : ‖u Z j‖ ≤ b j / t^j := by
    unfold u
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact div_le_div_of_nonneg_right ((hf j).2.1 Z hZ) (by positivity)
  have right (Z) (hZ : Z ∈ B) (j) : ‖v Z j‖ ≤ b j / t^j := by
    unfold v u
    rw [div_pow, ← sub_div, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    exact div_le_div_of_nonneg_right ((hf j).2.2 Z hZ) (by positivity)
  have tr (Z) (hZ : Z ∈ A ∪ B) : ‖Z.trace/(t:ℂ)‖ ≤ M/t := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact div_le_div_of_nonneg_right (top Z hZ) ht.le
  have endterm (Z : Space m) (hz : Z.trace = (t:ℂ)) (w : ℕ → ℂ) :
      joinTerms (Z.trace/(t:ℂ)) N w = w N := by
    have tn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp [joinTerms, hz, div_self tn]
  refine ⟨fun Z => joinTerms (Z.trace/(t:ℂ)) N (u Z),
    joinTerms_poly N f (fun j => (hf j).1.poly), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun Z hZ => joinTerms_norm (tr Z (.inl hZ)) (left Z hZ) bound
  · intro Z hZ
    rw [joinTerms_compl]
    exact joinTerms_norm (tr Z (.inr hZ)) (right Z hZ) bound
  · intro Z hZ hz
    change ‖joinTerms (Z.trace/(t:ℂ)) N (u Z)‖ ≤ b N/t^N
    rw [endterm Z hz]
    exact left Z hZ N
  · intro Z hZ hz
    rw [joinTerms_compl, endterm Z hz]
    exact right Z hZ N
  · intro Z
    refine ⟨joinCoeff (Z.trace/(t:ℂ)) (u Z),fun z => ?_⟩
    have sc : u (z • Z) = fun j => z^j * u Z j := by
      funext j
      unfold u
      rw [(hf j).1.scale, mul_div_assoc]
    change joinTerms ((z • Z).trace/(t:ℂ)) N (u (z • Z)) = _
    rw [trace_smul,smul_eq_mul,mul_div_assoc,sc]
    exact joinTerms_scale z _ _ _

theorem splitCost_of_decomposes {A B : Set (Space m)} {t M D : ℝ} {b : ℕ → ℝ}
    (ht : 0 < t) (hm : 0 ≤ M) (top : ∀ Z ∈ A ∪ B, ‖Z.trace‖ ≤ M)
    (hb : ∀ n, 0 ≤ b n) (dec : ∀ n, Decomposes A B n (b n))
    (bound : ∀ n, ∑ j ∈ Finset.range (n+1), b j / t^j ≤ D)
    (lim : Tendsto (fun j => b j / t^j) atTop (𝓝 0)) :
    SplitCost A B t ((1 + M/t)*D) := by
  have hd : 0 ≤ D := (hb 0).trans (by simpa using bound 0 : b 0 ≤ D)
  refine ⟨by positivity, ?_⟩
  intro ε he
  obtain ⟨N,heN⟩ := (lim.eventually (gt_mem_nhds he)).exists
  change b N / t^N < ε at heN
  obtain ⟨f,hf,l,r,ll,rr,_⟩ :=
    (degreeSplit_of_decomposes ht hm top dec N (bound N)).relax le_rfl heN.le
  exact ⟨f,hf,l,r,ll,rr⟩

end QuantumSpectral

#print axioms QuantumSpectral.SplitCost
#print axioms QuantumSpectral.DegreeSplit
#print axioms QuantumSpectral.DegreeSplit.relax
#print axioms QuantumSpectral.degreeSplit_of_decomposes
#print axioms QuantumSpectral.splitCost_of_decomposes
