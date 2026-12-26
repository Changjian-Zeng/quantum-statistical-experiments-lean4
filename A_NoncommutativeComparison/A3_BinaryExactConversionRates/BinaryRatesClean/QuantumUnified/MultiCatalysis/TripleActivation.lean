module

public import QuantumUnified.Basic
public import QuantumUnified.MultiCatalysis.BinaryCancellation

/-!
# Triple-Hypothesis (`h = 3`) Catalytic Activation & `h = 2` vs `h = 3` Phase Transition (`Section 05 Main III`)

Formalizes on the exact same `QuantumUnified/Basic.lean` physical `CPTPMap` foundation:
1. **Deterministic Rank-One Kraus Channels (`CPTPMap.ofClassicalMap`)**:
   Any finite classical index map `f : Fin d₁ → Fin d₂` induces a physical `CPTPMap d₁ d₂` with `r = d₁`
   explicit rank-one Kraus operators `K_k = |f(k)⟩⟨k|` satisfying `∑ k, K_kᴴ K_k = I`, acting as
   exact probability pushforward on diagonal density matrices;
2. **Unassisted Full-Quantum (`CPTPMap` & `PTPMap`) Impossibility for `h = 3` (`Section 05 Main III §2`)**:
   For the 3-hypothesis faithful quantum experiment family `(tripleSourceExp B, tripleTargetExp B)`
   with `B ∈ (0, 1/3)`, `A = (1 - B)/2`, `S = A - B = (1 - 3B)/2 > 0`:
   - In the diagonal-trace regime `3B < S` (i.e. `0 < B < 1/9`, instantiated at `B = 1/10` where
     `3B = 6/20 < 7/20 = S`), the star component `diag(S, 0, 0, 0) ≼ₗ X_i` alone carries trace `S`
     strictly exceeding the total output minimum-diagonal trace bound `3B`;
   - More strongly, across the **entire** parameter interval `0 < B < 1/3`, the joint Loewner
     minorant `diag(S, B, B, B) ≼ₗ X_i` of trace `S + 3B > 3B` blocks **every** Positive
     Trace-Preserving map (`¬ PTPConvertible`), hence blocks **every** physical quantum channel
     (`¬ ExactConvertible`);
3. **Explicit `12 → 9` Rank-One Kraus Catalytic Activation (`Section 05 Main III §2`)**:
   Coupling to the 3-dimensional pairwise non-orthogonal mixed-state catalyst `tripleCatalystExp`
   (`C_0 = diag(0, 1/2, 1/2)`, `C_1 = diag(1/2, 0, 1/2)`, `C_2 = diag(1/2, 1/2, 0)`, with
   `∑_i C_i = I₃` and `Tr(C_i C_j) ≥ 1/4 > 0`), an explicit `CPTPMap 12 9` with `12` rank-one Kraus
   operators achieves exact independent-return conversion `Φ(X_i ⊗ C_i) = Y_i ⊗ C_i` for all `i ∈ Fin 3`;
4. **`h = 2` Rigidity vs `h = 3` Activation Phase Transition Theorem**:
   Combines `BinaryCancellation.lean` and `TripleActivation.lean` under identical definitions of
   `ExactConvertible` and `CatalyticConvertible`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumUnified.MultiCatalysis

open Matrix BigOperators QuantumUnified
open scoped ComplexConjugate

/-! ## 1. Diagonal Quantum States & Deterministic Rank-One Kraus Channels -/

lemma vecQuad_diagonal_ofReal {d : ℕ} (w : Fin d → ℝ) (v : Fin d → ℂ) :
    (vecQuad (Matrix.diagonal fun i => (w i : ℂ)) v).re =
      ∑ i : Fin d, w i * Complex.normSq (v i) := by
  simp only [vecQuad, mulVec, dotProduct, Matrix.diagonal_apply, Pi.star_apply,
    RCLike.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    have hmul : (starRingEnd ℂ) (v i) * ((w i : ℂ) * v i) =
        ((w i * Complex.normSq (v i) : ℝ) : ℂ) := by
      calc
        (starRingEnd ℂ) (v i) * ((w i : ℂ) * v i)
            = (w i : ℂ) * (v i * (starRingEnd ℂ) (v i)) := by ring
        _ = (w i : ℂ) * (Complex.normSq (v i) : ℂ) := by rw [Complex.mul_conj]
        _ = ((w i * Complex.normSq (v i) : ℝ) : ℂ) := by push_cast; rfl
    rw [hmul, Complex.ofReal_re]
  · intro j _ hj
    simp [hj.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma isHermitian_diagonal_ofReal {d : ℕ} (w : Fin d → ℝ) :
    (Matrix.diagonal fun i => (w i : ℂ)).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [conjTranspose_apply]
  · simp [conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]

lemma isPSD_diagonal_ofReal {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i : Fin d, 0 ≤ w i) :
    IsPSD (Matrix.diagonal fun i => (w i : ℂ)) := by
  refine ⟨isHermitian_diagonal_ofReal w, fun v => ?_⟩
  rw [vecQuad_diagonal_ofReal]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Complex.normSq_nonneg (v i))

lemma isPD_diagonal_ofReal {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i : Fin d, 0 < w i) :
    IsPD (Matrix.diagonal fun i => (w i : ℂ)) := by
  refine ⟨isHermitian_diagonal_ofReal w, fun v hv => ?_⟩
  rw [vecQuad_diagonal_ofReal]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, v i ≠ 0 := Function.ne_iff.mp hv
  exact Finset.sum_pos'
    (fun i _ => mul_nonneg (le_of_lt (hw i)) (Complex.normSq_nonneg (v i)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hw i₀) (Complex.normSq_pos.mpr hi₀)⟩

lemma trace_diagonal_ofReal {d : ℕ} (w : Fin d → ℝ) :
    Matrix.trace (Matrix.diagonal fun i => (w i : ℂ)) = ((∑ i : Fin d, w i : ℝ) : ℂ) := by
  simp [Matrix.trace, Matrix.diag, Complex.ofReal_sum]

lemma diagonal_matTensor {d₁ d₂ : ℕ} (p : Fin d₁ → ℂ) (q : Fin d₂ → ℂ) :
    Matrix.diagonal p ⊗ₘ Matrix.diagonal q =
      Matrix.diagonal (fun idx =>
        p (finProdFinEquiv.symm idx).1 * q (finProdFinEquiv.symm idx).2) := by
  ext idx₁ idx₂
  rw [matTensor_apply]
  by_cases h : idx₁ = idx₂
  · subst h
    simp
  · rw [Matrix.diagonal_apply_ne _ h]
    have hne : finProdFinEquiv.symm idx₁ ≠ finProdFinEquiv.symm idx₂ :=
      fun heq => h (finProdFinEquiv.symm.injective heq)
    by_cases h1 : (finProdFinEquiv.symm idx₁).1 = (finProdFinEquiv.symm idx₂).1
    · have h2 : (finProdFinEquiv.symm idx₁).2 ≠ (finProdFinEquiv.symm idx₂).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      rw [Matrix.diagonal_apply_ne _ h2, mul_zero]
    · rw [Matrix.diagonal_apply_ne _ h1, zero_mul]

/-- Rank-one transition Kraus operator `K_k = |f(k)⟩⟨k|`. -/
def classicalKraus {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) (k : Fin d₁) :
    Matrix (Fin d₂) (Fin d₁) ℂ :=
  Matrix.of fun y x => if y = f k ∧ x = k then 1 else 0

lemma classicalKraus_conjTranspose_mul {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) (k : Fin d₁) :
    (classicalKraus f k)ᴴ * classicalKraus f k =
      Matrix.of fun x₁ x₂ => if x₁ = k ∧ x₂ = k then 1 else 0 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, conjTranspose_apply, classicalKraus, Matrix.of_apply]
  rw [Finset.sum_eq_single (f k)]
  · by_cases hx₁ : x₁ = k <;> by_cases hx₂ : x₂ = k <;> simp [hx₁, hx₂]
  · intro y _ hy
    simp [hy]
  · intro hfk; exact False.elim (hfk (Finset.mem_univ (f k)))

/-- Physical `CPTPMap` induced by a deterministic classical map `f : Fin d₁ → Fin d₂`,
    realized by `r = d₁` explicit rank-one Kraus operators. -/
def CPTPMap.ofClassicalMap {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) : CPTPMap d₁ d₂ where
  r := d₁
  K := classicalKraus f
  trace_preserving := by
    ext x₁ x₂
    simp only [Matrix.sum_apply, classicalKraus_conjTranspose_mul, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single x₁]
    · by_cases hx : x₁ = x₂
      · subst hx; simp
      · have hne : x₂ ≠ x₁ := Ne.symm hx
        simp [hx, hne]
    · intro k _ hk
      have hne : x₁ ≠ k := Ne.symm hk
      simp [hne]
    · intro hx₁; exact False.elim (hx₁ (Finset.mem_univ x₁))

lemma classicalKraus_conj_diagonal {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂)
    (p : Fin d₁ → ℂ) (k : Fin d₁) :
    classicalKraus f k * Matrix.diagonal p * (classicalKraus f k)ᴴ =
      Matrix.diagonal (fun y => if y = f k then p k else 0) := by
  ext y₁ y₂
  have hleft : (classicalKraus f k * Matrix.diagonal p) y₁ =
      fun x => if y₁ = f k ∧ x = k then p k else 0 := by
    ext x
    simp only [Matrix.mul_apply, classicalKraus, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single k]
    · by_cases hy : y₁ = f k <;> by_cases hx : k = x
      · subst hx; simp [hy]
      · have hxk : x ≠ k := Ne.symm hx; simp [hy, hx, hxk]
      · simp [hy]
      · simp [hy]
    · intro j _ hj; simp [hj]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [Matrix.mul_apply]
  conv_lhs =>
    arg 2; ext x
    rw [congrFun hleft x]
  simp only [conjTranspose_apply, classicalKraus, Matrix.of_apply]
  rw [Finset.sum_eq_single k]
  · by_cases hy₁ : y₁ = f k <;> by_cases hy₂ : y₂ = f k
    · have hyy : y₁ = y₂ := hy₁.trans hy₂.symm
      subst hyy; simp [hy₁]
    · have hne : y₁ ≠ y₂ := fun h => hy₂ (h ▸ hy₁)
      rw [Matrix.diagonal_apply_ne _ hne]
      simp [hy₁, hy₂]
    · have hne : y₁ ≠ y₂ := fun h => hy₁ (h ▸ hy₂)
      rw [Matrix.diagonal_apply_ne _ hne]
      simp [hy₁, hy₂]
    · by_cases hyy : y₁ = y₂
      · subst hyy; simp [hy₁]
      · rw [Matrix.diagonal_apply_ne _ hyy]
        simp [hy₁]
  · intro x _ hx; simp [hx]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

lemma CPTPMap.ofClassicalMap_apply_diagonal {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂)
    (p : Fin d₁ → ℂ) :
    (CPTPMap.ofClassicalMap f).apply (Matrix.diagonal p) =
      Matrix.diagonal (fun y => ∑ k : Fin d₁, if y = f k then p k else 0) := by
  unfold CPTPMap.apply CPTPMap.ofClassicalMap
  dsimp only
  ext y₁ y₂
  simp only [Matrix.sum_apply, classicalKraus_conj_diagonal]
  by_cases hy : y₁ = y₂
  · subst hy
    simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ hy]

/-! ## 2. The `h = 3` Source, Target, and Mixed-State Catalyst Family (`Section 05 Main III §2`) -/

/-- Parameter `A(B) = (1 - B) / 2`. -/
def tripleParamA (B : ℝ) : ℝ := (1 - B) / 2

/-- Star-symbol shared weight `S(B) = A(B) - B = (1 - 3B) / 2`. -/
def tripleParamS (B : ℝ) : ℝ := tripleParamA B - B

/-- 3-hypothesis 4D diagonal source probability table:
    - Row 0: `(S, A, B, B)`
    - Row 1: `(S, B, A, B)`
    - Row 2: `(S, B, B, A)` -/
def tripleSourceWeights (B : ℝ) : Fin 3 → Fin 4 → ℝ
  | 0 => ![tripleParamS B, tripleParamA B, B, B]
  | 1 => ![tripleParamS B, B, tripleParamA B, B]
  | 2 => ![tripleParamS B, B, B, tripleParamA B]

/-- 3-hypothesis 3D diagonal target probability table:
    - Row 0: `(B, A, A)`
    - Row 1: `(A, B, A)`
    - Row 2: `(A, A, B)` -/
def tripleTargetWeights (B : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0 => ![B, tripleParamA B, tripleParamA B]
  | 1 => ![tripleParamA B, B, tripleParamA B]
  | 2 => ![tripleParamA B, tripleParamA B, B]

/-- 3-hypothesis 3D pairwise non-orthogonal mixed-state catalyst weights:
    hypothesis `i` is uniform (`1/2, 1/2`) over `{k ∈ Fin 3 : k ≠ i}`. -/
def tripleCatalystWeights : Fin 3 → Fin 3 → ℝ
  | 0 => ![0, 1 / 2, 1 / 2]
  | 1 => ![1 / 2, 0, 1 / 2]
  | 2 => ![1 / 2, 1 / 2, 0]

/-- Source quantum statistical experiment `X(B) : Experiment 3 4`. -/
def tripleSourceExp (B : ℝ) : Experiment 3 4 :=
  fun i => Matrix.diagonal fun x => (tripleSourceWeights B i x : ℂ)

/-- Target quantum statistical experiment `Y(B) : Experiment 3 3`. -/
def tripleTargetExp (B : ℝ) : Experiment 3 3 :=
  fun i => Matrix.diagonal fun y => (tripleTargetWeights B i y : ℂ)

/-- 3D pairwise non-orthogonal mixed-state catalyst `C : Experiment 3 3`. -/
def tripleCatalystExp : Experiment 3 3 :=
  fun i => Matrix.diagonal fun k => (tripleCatalystWeights i k : ℂ)

lemma tripleSourceExp_isFaithful {B : ℝ} (hB0 : 0 < B) (hB1 : B < 1 / 3) :
    IsFaithfulExperiment (tripleSourceExp B) := by
  have hA : 0 < tripleParamA B := by unfold tripleParamA; linarith
  have hS : 0 < tripleParamS B := by unfold tripleParamS tripleParamA; linarith
  intro i
  refine ⟨isPD_diagonal_ofReal (fun x => ?_), ?_⟩
  · fin_cases i <;> fin_cases x <;>
      dsimp [tripleSourceWeights] <;> assumption
  · rw [tripleSourceExp, trace_diagonal_ofReal]
    fin_cases i <;>
    · simp only [Fin.sum_univ_four, tripleSourceWeights, tripleParamS, tripleParamA,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      push_cast; ring

lemma tripleTargetExp_isFaithful {B : ℝ} (hB0 : 0 < B) (hB1 : B < 1 / 3) :
    IsFaithfulExperiment (tripleTargetExp B) := by
  have hA : 0 < tripleParamA B := by unfold tripleParamA; linarith
  intro i
  refine ⟨isPD_diagonal_ofReal (fun y => ?_), ?_⟩
  · fin_cases i <;> fin_cases y <;>
      dsimp [tripleTargetWeights] <;> assumption
  · rw [tripleTargetExp, trace_diagonal_ofReal]
    fin_cases i <;>
    · simp only [Fin.sum_univ_three, tripleTargetWeights, tripleParamA,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      push_cast; ring

/-- `tripleCatalystExp` is a valid pairwise non-orthogonal 3D quantum catalyst
    (`Tr(C_i C_j) = 1/2` for `i = j` and `1/4` for `i ≠ j`), whose union support spans `ℂ³`
    (`C_0 + C_1 + C_2 = I_3`), while having NO common faithful support (`¬ IsFaithfulExperiment`). -/
theorem tripleCatalystExp_properties :
    IsPairwiseNonOrthogonal tripleCatalystExp ∧
    (∑ i : Fin 3, tripleCatalystExp i = 1) ∧
    ¬ IsFaithfulExperiment tripleCatalystExp := by
  refine ⟨⟨by norm_num, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    refine ⟨isPSD_diagonal_ofReal (fun k => ?_), ?_⟩
    · fin_cases i <;> fin_cases k <;> norm_num [tripleCatalystWeights]
    · rw [tripleCatalystExp, trace_diagonal_ofReal]
      fin_cases i <;> norm_num [Fin.sum_univ_three, tripleCatalystWeights]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [tripleCatalystExp, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_three, Matrix.diagonal_apply, tripleCatalystWeights]
  · ext r c
    fin_cases r <;> fin_cases c <;>
      norm_num [tripleCatalystExp, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.one_apply, tripleCatalystWeights]
  · intro hfaith
    have hpd0 : IsPD (tripleCatalystExp 0) := (hfaith 0).1
    have hne : (Pi.single (0 : Fin 3) (1 : ℂ) : Fin 3 → ℂ) ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      norm_num at h0
    have hpos := hpd0.2 (Pi.single 0 1) hne
    rw [vecQuad_stdBasis] at hpos
    norm_num [tripleCatalystExp, tripleCatalystWeights] at hpos

/-! ## 3. Unassisted Full-Quantum (`PTPMap` & `CPTPMap`) Impossibility Theorems -/

/-- Star-symbol minorant `M_star(B) = diag(S(B), 0, 0, 0)` shared by all three rows of `X(B)`. -/
def tripleStarMinorant (B : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal (![(tripleParamS B : ℂ), 0, 0, 0])

/-- Joint full-diagonal minorant `M_joint(B) = diag(S(B), B, B, B)` shared by all three rows of `X(B)`. -/
def tripleJointMinorant (B : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal (![(tripleParamS B : ℂ), (B : ℂ), (B : ℂ), (B : ℂ)])

/-- Diagonal-Trace Impossibility Lemma (`3B < S(B)`):
    Even using ONLY the star component `M_star = diag(S, 0, 0, 0) ≼ₗ X_i`, any Positive
    Trace-Preserving map `Ψ` sending `X_i ↦ Y_i` must obey `S(B) ≤ 3B`. Hence when `3B < S(B)`
    (i.e. `0 < B < 1/9`, including `B = 1/10`), unassisted conversion is strictly impossible! -/
theorem triple_unassisted_impossible_of_diagonal_bound
    {B : ℝ} (hB0 : 0 < B) (hdiag : 3 * B < tripleParamS B) :
    ¬ PTPConvertible (tripleSourceExp B) (tripleTargetExp B) := by
  rintro ⟨Ψ, hΨ⟩
  have hS_pos : 0 < tripleParamS B := lt_trans (by linarith) hdiag
  have hA_pos : 0 < tripleParamA B := by unfold tripleParamS at hS_pos; linarith
  have hM_psd : IsPSD (tripleStarMinorant B) := by
    have heq : tripleStarMinorant B =
        Matrix.diagonal (fun x : Fin 4 => ((![tripleParamS B, 0, 0, 0] : Fin 4 → ℝ) x : ℂ)) := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [tripleStarMinorant]
    rw [heq]
    exact isPSD_diagonal_ofReal (fun x => by fin_cases x <;> dsimp <;> linarith)
  have hM_le : ∀ i : Fin 3, IsPSD (tripleSourceExp B i - tripleStarMinorant B) := by
    intro i
    let diffW : Fin 4 → ℝ := fun x =>
      tripleSourceWeights B i x - (![tripleParamS B, 0, 0, 0] : Fin 4 → ℝ) x
    have heq : tripleSourceExp B i - tripleStarMinorant B =
        Matrix.diagonal (fun x => (diffW x : ℂ)) := by
      ext r c
      fin_cases i <;> fin_cases r <;> fin_cases c <;>
        simp [tripleSourceExp, tripleStarMinorant, diffW]
    rw [heq]
    refine isPSD_diagonal_ofReal (fun x => ?_)
    fin_cases i <;> fin_cases x <;>
      dsimp [diffW, tripleSourceWeights] <;> linarith
  let W := Ψ.toLinearMap (tripleStarMinorant B)
  have hdiag_le : ∀ i : Fin 3, (W i i).re ≤ B := by
    intro i
    have hdiff_psd : IsPSD (tripleTargetExp B i - W) := by
      have hlin : tripleTargetExp B i - W =
          Ψ.toLinearMap (tripleSourceExp B i - tripleStarMinorant B) := by
        rw [map_sub, hΨ i]
      rw [hlin]
      exact Ψ.map_psd _ (hM_le i)
    have hnn := hdiff_psd.diag_re_nonneg i
    simp only [Matrix.sub_apply, Complex.sub_re] at hnn
    have hyii : (tripleTargetExp B i i i).re = B := by
      fin_cases i <;> simp [tripleTargetExp, tripleTargetWeights]
    linarith
  have htrW : (Matrix.trace W).re = tripleParamS B := by
    rw [Ψ.map_trace]
    simp [tripleStarMinorant, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  have htr_sum : (Matrix.trace W).re = (W 0 0).re + (W 1 1).re + (W 2 2).re := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Complex.add_re]
  have h0 := hdiag_le 0
  have h1 := hdiag_le 1
  have h2 := hdiag_le 2
  linarith

/-- Full-Regime Unassisted Impossibility Theorem (`0 < B < 1/3`):
    Using the maximal shared minorant `M_joint(B) = diag(S(B), B, B, B) ≼ₗ X_i` of trace
    `S(B) + 3B > 3B`, NO Positive Trace-Preserving map (`PTPMap`) and consequently NO physical
    quantum channel (`CPTPMap`) can convert `tripleSourceExp B` to `tripleTargetExp B` for ANY
    `B ∈ (0, 1/3)`! -/
theorem triple_unassisted_ptp_impossible
    {B : ℝ} (hB1 : B < 1 / 3) :
    ¬ PTPConvertible (tripleSourceExp B) (tripleTargetExp B) := by
  rintro ⟨Ψ, hΨ⟩
  have hS_pos : 0 < tripleParamS B := by unfold tripleParamS tripleParamA; linarith
  have hM_le : ∀ i : Fin 3, IsPSD (tripleSourceExp B i - tripleJointMinorant B) := by
    intro i
    let diffW : Fin 4 → ℝ := fun x =>
      tripleSourceWeights B i x - (![tripleParamS B, B, B, B] : Fin 4 → ℝ) x
    have heq : tripleSourceExp B i - tripleJointMinorant B =
        Matrix.diagonal (fun x => (diffW x : ℂ)) := by
      ext r c
      fin_cases i <;> fin_cases r <;> fin_cases c <;>
        simp [tripleSourceExp, tripleJointMinorant, diffW]
    rw [heq]
    refine isPSD_diagonal_ofReal (fun x => ?_)
    fin_cases i <;> fin_cases x <;>
      dsimp [diffW, tripleSourceWeights, tripleParamS, tripleParamA] <;> linarith
  let W := Ψ.toLinearMap (tripleJointMinorant B)
  have hdiag_le : ∀ i : Fin 3, (W i i).re ≤ B := by
    intro i
    have hdiff_psd : IsPSD (tripleTargetExp B i - W) := by
      have hlin : tripleTargetExp B i - W =
          Ψ.toLinearMap (tripleSourceExp B i - tripleJointMinorant B) := by
        rw [map_sub, hΨ i]
      rw [hlin]
      exact Ψ.map_psd _ (hM_le i)
    have hnn := hdiff_psd.diag_re_nonneg i
    simp only [Matrix.sub_apply, Complex.sub_re] at hnn
    have hyii : (tripleTargetExp B i i i).re = B := by
      fin_cases i <;> simp [tripleTargetExp, tripleTargetWeights]
    linarith
  have htrW : (Matrix.trace W).re = tripleParamS B + 3 * B := by
    rw [Ψ.map_trace]
    have htrJ : Matrix.trace (tripleJointMinorant B) =
        ((tripleParamS B + 3 * B : ℝ) : ℂ) := by
      unfold tripleJointMinorant
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Matrix.diagonal_apply_eq]
      have h2 : (![(tripleParamS B : ℂ), (B : ℂ), (B : ℂ), (B : ℂ)] : Fin 4 → ℂ) 2 = (B : ℂ) := rfl
      have h3 : (![(tripleParamS B : ℂ), (B : ℂ), (B : ℂ), (B : ℂ)] : Fin 4 → ℂ) 3 = (B : ℂ) := rfl
      rw [Matrix.cons_val_zero, Matrix.cons_val_one, h2, h3]
      push_cast; ring
    rw [htrJ, Complex.ofReal_re]
  have htr_sum : (Matrix.trace W).re = (W 0 0).re + (W 1 1).re + (W 2 2).re := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Complex.add_re]
  have h0 := hdiag_le 0
  have h1 := hdiag_le 1
  have h2 := hdiag_le 2
  linarith

theorem triple_unassisted_cptp_impossible
    {B : ℝ} (hB1 : B < 1 / 3) :
    ¬ ExactConvertible (tripleSourceExp B) (tripleTargetExp B) :=
  fun hex => triple_unassisted_ptp_impossible hB1 hex.toPTP

/-! ## 4. Explicit `12 → 9` Rank-One Kraus Catalytic Activation Channel (`Section 05 Main III §2`) -/

/-- Explicit classical index map on `(x, k) ∈ Fin 4 × Fin 3 → (y, k) ∈ Fin 3 × Fin 3`:
    - Catalyst label `k` (indicating that hypothesis `k` is excluded) is returned unchanged;
    - For `k = 0` (active pair `{1, 2}`): `x ∈ {0(*), 1} ↦ 0`, `x = 2 ↦ 2`, `x = 3 ↦ 1`;
    - For `k = 1` (active pair `{0, 2}`): `x ∈ {0(*), 2} ↦ 1`, `x = 1 ↦ 2`, `x = 3 ↦ 0`;
    - For `k = 2` (active pair `{0, 1}`): `x ∈ {0(*), 3} ↦ 2`, `x = 1 ↦ 1`, `x = 2 ↦ 0`. -/
def triplePermPair : Fin 4 × Fin 3 → Fin 3 × Fin 3
  | (x, 0) =>
      match x with
      | 0 => (0, 0)
      | 1 => (0, 0)
      | 2 => (2, 0)
      | 3 => (1, 0)
  | (x, 1) =>
      match x with
      | 0 => (1, 1)
      | 1 => (2, 1)
      | 2 => (1, 1)
      | 3 => (0, 1)
  | (x, 2) =>
      match x with
      | 0 => (2, 2)
      | 1 => (1, 2)
      | 2 => (0, 2)
      | 3 => (2, 2)

/-- Flattened classical index function `Fin (4 * 3) → Fin (3 * 3)`. -/
def triplePermFlat : Fin (4 * 3) → Fin (3 * 3) :=
  fun idx => finProdFinEquiv (triplePermPair (finProdFinEquiv.symm idx))

/-- Explicit `12`-Kraus physical `CPTPMap (4 * 3) (3 * 3)` realizing catalytic activation. -/
def tripleActivationChannel : CPTPMap (4 * 3) (3 * 3) :=
  CPTPMap.ofClassicalMap triplePermFlat

theorem tripleActivationChannel_num_kraus :
    tripleActivationChannel.r = 12 := rfl

/-- Exact algebraic transport identity: for **every** `B : ℝ` and all `i ∈ Fin 3`,
    `tripleActivationChannel` maps `X_i(B) ⊗ C_i` to `Y_i(B) ⊗ C_i` with zero error! -/
theorem tripleActivationChannel_exact_transport (B : ℝ) (i : Fin 3) :
    tripleActivationChannel.apply (tripleSourceExp B i ⊗ₘ tripleCatalystExp i) =
      tripleTargetExp B i ⊗ₘ tripleCatalystExp i := by
  unfold tripleActivationChannel tripleSourceExp tripleTargetExp tripleCatalystExp
  rw [diagonal_matTensor, diagonal_matTensor, CPTPMap.ofClassicalMap_apply_diagonal]
  congr 1
  ext outIdx
  rw [← finProdFinEquiv.sum_comp]
  simp only [triplePermFlat, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  obtain ⟨⟨y, k⟩, rfl⟩ := finProdFinEquiv.surjective outIdx
  simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  fin_cases i <;> fin_cases y <;> fin_cases k <;>
  · simp only [Fin.sum_univ_four, Fin.sum_univ_three, triplePermPair,
      tripleSourceWeights, tripleTargetWeights, tripleCatalystWeights,
      tripleParamS, tripleParamA,
      Prod.mk.injEq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    first | (norm_num; done) | (norm_num; ring)

theorem triple_catalytic_convertible (B : ℝ) :
    CatalyticConvertibleWith (tripleSourceExp B) (tripleTargetExp B) tripleCatalystExp :=
  ⟨tripleActivationChannel, fun i => tripleActivationChannel_exact_transport B i⟩

theorem triple_catalytic_activation_family {B : ℝ} (hB0 : 0 < B) (hB1 : B < 1 / 3) :
    IsFaithfulExperiment (tripleSourceExp B) ∧
    IsFaithfulExperiment (tripleTargetExp B) ∧
    ¬ PTPConvertible (tripleSourceExp B) (tripleTargetExp B) ∧
    ¬ ExactConvertible (tripleSourceExp B) (tripleTargetExp B) ∧
    CatalyticConvertible (tripleSourceExp B) (tripleTargetExp B) :=
  ⟨tripleSourceExp_isFaithful hB0 hB1,
   tripleTargetExp_isFaithful hB0 hB1,
   triple_unassisted_ptp_impossible hB1,
   triple_unassisted_cptp_impossible hB1,
   ⟨3, tripleCatalystExp, tripleCatalystExp_properties.1, triple_catalytic_convertible B⟩⟩

/-! ## 5. Concrete Rational Witness (`B = 1/10`, `3B = 6/20 < 7/20 = S`) & Phase Transition -/

/-- Canonical rational `h = 3` source experiment at `B = 1/10` (`S = 7/20, A = 9/20, B = 2/20`). -/
def tripleRationalSourceExp : Experiment 3 4 := tripleSourceExp (1 / 10)

/-- Canonical rational `h = 3` target experiment at `B = 1/10` (`B = 2/20, A = 9/20`). -/
def tripleRationalTargetExp : Experiment 3 3 := tripleTargetExp (1 / 10)

theorem triple_rational_catalytic_activation :
    3 * (1 / 10 : ℝ) < tripleParamS (1 / 10) ∧
    IsFaithfulExperiment tripleRationalSourceExp ∧
    IsFaithfulExperiment tripleRationalTargetExp ∧
    ¬ PTPConvertible tripleRationalSourceExp tripleRationalTargetExp ∧
    ¬ ExactConvertible tripleRationalSourceExp tripleRationalTargetExp ∧
    (tripleActivationChannel.r = 12 ∧
      ∀ i : Fin 3,
        tripleActivationChannel.apply (tripleRationalSourceExp i ⊗ₘ tripleCatalystExp i) =
          tripleRationalTargetExp i ⊗ₘ tripleCatalystExp i) ∧
    CatalyticConvertible tripleRationalSourceExp tripleRationalTargetExp := by
  have hbud : 3 * (1 / 10 : ℝ) < tripleParamS (1 / 10) := by
    norm_num [tripleParamS, tripleParamA]
  have hfam := triple_catalytic_activation_family
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1 / 3)
  exact ⟨hbud, hfam.1, hfam.2.1, hfam.2.2.1, hfam.2.2.2.1,
    ⟨rfl, fun i => tripleActivationChannel_exact_transport (1 / 10) i⟩,
    hfam.2.2.2.2⟩

/-- **Pillar III Unified Phase Transition Theorem (`h = 2` Rigidity vs `h = 3` Activation)**:
    On the exact same `QuantumUnified.Basic` definitions of `ExactConvertible` (`CPTPMap`) and
    `CatalyticConvertible` (`IsPairwiseNonOrthogonal` independent-return mixed-state catalysts):
    1. **At `h = 2` (Universal Catalytic Cancellation)**: For every binary pure-state pair with
       `|⟨φ₀, φ₁⟩| < |⟨ψ₀, ψ₁⟩|`, NO finite-dimensional pairwise non-orthogonal mixed-state
       catalyst of any dimension can enable `CatalyticConvertible`;
    2. **At `h = 3` (Strict Catalytic Activation)**: There exist faithful full-rank 3-hypothesis
       experiments (`tripleRationalSourceExp`, `tripleRationalTargetExp`) that are strictly
       unconvertible under ALL physical quantum channels (`¬ ExactConvertible`, and even
       `¬ PTPConvertible`), yet become **single-shot zero-error convertible** (`CatalyticConvertible`)
       via an explicit 12-Kraus `CPTPMap` coupled to a 3D pairwise non-orthogonal catalyst! -/
theorem multi_hypothesis_catalysis_phase_transition :
    (∀ {d₁ d₂ : ℕ} {ψ₀ ψ₁ : Fin d₁ → ℂ} {φ₀ φ₁ : Fin d₂ → ℂ},
      IsUnitVec ψ₀ → IsUnitVec ψ₁ → IsUnitVec φ₀ → IsUnitVec φ₁ →
      cMod (vecInner φ₀ φ₁) < cMod (vecInner ψ₀ ψ₁) →
      ¬ CatalyticConvertible (purePairExp ψ₀ ψ₁) (purePairExp φ₀ φ₁)) ∧
    (∃ (X : Experiment 3 4) (Y : Experiment 3 3),
      IsFaithfulExperiment X ∧
      IsFaithfulExperiment Y ∧
      ¬ PTPConvertible X Y ∧
      ¬ ExactConvertible X Y ∧
      CatalyticConvertible X Y) :=
  ⟨fun hψ₀ hψ₁ hφ₀ hφ₁ hlt =>
      binary_pure_no_single_shot_catalytic hψ₀ hψ₁ hφ₀ hφ₁ hlt,
   ⟨tripleRationalSourceExp, tripleRationalTargetExp,
    triple_rational_catalytic_activation.2.1,
    triple_rational_catalytic_activation.2.2.1,
    triple_rational_catalytic_activation.2.2.2.1,
    triple_rational_catalytic_activation.2.2.2.2.1,
    triple_rational_catalytic_activation.2.2.2.2.2.2⟩⟩

end QuantumUnified.MultiCatalysis
