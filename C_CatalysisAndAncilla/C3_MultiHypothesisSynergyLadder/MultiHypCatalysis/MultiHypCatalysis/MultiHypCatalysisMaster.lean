module

public import MultiHypCatalysis.Basic
public import MultiHypCatalysis.SynergyPhaseHierarchy
public import MultiHypCatalysis.ProjectivePlaneRigidity
public import MultiHypCatalysis.SixHypUndecidability

/-!
# Synergistic Activation Phase Transitions and Algorithmic Undecidability in Multi-Hypothesis Quantum Catalysis

This top-level master module aggregates and exports the three flagship pillars of the theory of
multi-hypothesis quantum catalysis:

1. **Pillar I — Exact Synergy Activation Phase Hierarchy (`h = 2 → 3 → 4 → 5+`)**:
   - `pillar1_spanning_word_algebra`: Product catalytic non-zero spanning word algebra, empty-set
     membership, downward closure, and redundancy of repeating identical catalysts or taking
     positive tensor powers.
   - `pillar1_alternating_projection_prolongation`: Spectral-projection alternating prolongation
     lemma (`U (P Q)^{n+1} V = U (P Q P)^n P Q V ≠ 0` for all `n ≥ N₀`).
   - `pillar1_exact_upper_bounds_two_three_four`: Exact maximal spanning-subset and minimal
     all-way synergy bounds `1, 3, 24` for `h = 2, 3, 4`.
   - `pillar1_h_ge_five_winding_and_complete_realization`: Strict positive definiteness of the
     tridiagonal path Gram matrix `I + (1/4) A_path`, invariant five-color directed winding
     number `3b + 1` on `w_b = 0 (1 2 3)^b 4`, mutual spanning-word disjointness for `b₁ ≠ b₂`,
     complete quantum realization of every downward-closed subset family containing `∅` for all
     `h ≥ 5`, and unbounded minimal `r`-way synergy ensembles (`∞`).

2. **Pillar II — Near-Critical Root-Fidelity Stability and Symmetric Design / Projective Plane Rigidity**:
   - `pillar2_near_critical_symmetric_design_rigidity`: Quantitative near-critical discretization
     rigidity (`γ_* = (k - 1)/(h - 1)`, `δ₀ = 1 / (256 h^9)`) forcing `b = h`, exact column
     support `k`, `(h - 1) λ_int = k (k - 1)`, and symmetric `2-(h, k, λ_int)` block design
     structure `Nᵀ N = N Nᵀ = (k - λ_int) I_h + λ_int J_h` without assuming uniform weights or
     design existence; arithmetic non-existence under `(h - 1) ∤ k(k - 1)` (including `(5, 3)`);
     exact `1/k` uniformity at `δ₀ = 0`; and converse critical table realization.
   - `pillar2_projective_plane_and_fano_witness`: Equivalence between symmetric
     `2-(q^2 + q + 1, q + 1, 1)` designs and finite projective planes of order `q ≥ 2`,
     near-critical projective plane rigidity, and explicit machine-verified `7 × 7` Fano plane
     (`q = 2`, `{0, 1, 3} ⊂ ℤ/7ℤ`) critical probability table achieving `γ_* = 1 / 3`.

3. **Pillar III — Algorithmic Undecidability of Six-Hypothesis Universal Quantum Catalytic Comparison**:
   - `pillar3_f2_embedding_and_frobenius_gadget`: Faithful rational Pythagorean `(3/5, 4/5)`
     embedding `F_2 ↪ SO(3, ℚ)` and block-diagonal embeddings `F_2 × F_2 ↪ SO(6, ℚ)` and
     `F_2 × F_2 ↪ SO(6, ℝ)`, combined with the `s`-slot Frobenius zero-amplitude operator gadget
     on `E = (ℝ^{6×6})^{⊕ s} ⊕ ℝ^2` (`⟨u, U v⟩ = -6` off slot `0`,
     `⟨u, U v⟩ = Tr(G Tᵀ) - 6 = -(1/2) ‖G - T‖_F^2 ≤ 0` returning to slot `0`,
     `(∃ U ∈ ⟨A, B⟩, ⟨u, U v⟩ = 0) ↔ T ∈ ⟨g_0, ..., g_{s-1}⟩`, and `⟨u, U u⟩ ≥ 3`, `⟨v, U v⟩ ≥ 7`).
   - `pillar3_six_hypothesis_undecidability_master`: Strict positive definiteness of the `z = 1/100`
     6-block Gram matrix of fixed dimension `D(s) = 144 s + 10` (independent of input `w`),
     universal `[0, 5, 1, 2, 3, 4]` single-use non-gain, complete auxiliary-catalyst
     indistinguishability when `w ∉ H`, explicit straight-line path separating auxiliary catalyst
     `J` and fixed rational full-rank task `(X_*, Y_*)` (`6^6 A^5 B < S^{192}`, unassisted rate
     `< 1/32` vs single-shot `≥ 1` after full-block breakdown) when `w ∈ H`, and computability
     decision reduction to Mihailova's `F_2 × F_2` subgroup membership problem.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MultiHypCatalysis

open Matrix BigOperators

/-! ## Pillar I Master Theorems: Synergy Activation Phase Hierarchy (`h = 2 → 3 → 4 → 5+`) -/

/-- **Pillar I.1 — Product Catalytic Non-Zero Spanning Word Algebra**:
    Equivalence between `HasCommonSpanningWord K D` and existence of a non-zero spanning word on
    the subset tensor-product catalyst `subsetTensorExp K D`, empty-set membership, downward
    closure, and zero-synergy invariance under repeating identical catalysts or taking positive
    tensor powers. -/
theorem pillar1_spanning_word_algebra {h r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment h (d a)) :
    (∀ D : Finset (Fin r), HasSpanningWord (subsetTensorExp K D) ↔ HasCommonSpanningWord K D) ∧
    HasCommonSpanningWord K ∅ ∧
    (∀ {D₁ D₂ : Finset (Fin r)},
      D₁ ⊆ D₂ → HasCommonSpanningWord K D₂ → HasCommonSpanningWord K D₁) ∧
    (∀ {d_c : ℕ} (C : Experiment h d_c),
      ((∀ {D : Finset (Fin r)}, D.Nonempty →
          (HasCommonSpanningWord (fun _ : Fin r => C) D ↔ HasSpanningWord C)) ∧
        (HasSpanningWord C → ∀ D : Finset (Fin r), HasCommonSpanningWord (fun _ : Fin r => C) D)) ∧
      (∀ {m : ℕ}, 1 ≤ m → (HasSpanningWord (expTensorPow C m) ↔ HasSpanningWord C))) :=
  ⟨hasSpanningWord_subsetTensorExp_iff K,
   hasCommonSpanningWord_empty K,
   fun hsub h₂ => hasCommonSpanningWord_mono hsub h₂,
   fun C => ⟨hasCommonSpanningWord_replicate_const C,
             fun hm => hasSpanningWord_expTensorPow_iff C hm⟩⟩

/-- **Pillar I.2 — Alternating Orthogonal Projection Prolongation Core Theorem**:
    For Hermitian idempotent projections `P, Q` and matrices `U, V` with `U P Q V ≠ 0`,
    `U (P Q)^{n+1} V = U (P Q P)^n P Q V` holds for all `n ∈ ℕ` and remains non-zero for all
    sufficiently large `n ≥ N₀`. -/
theorem pillar1_alternating_projection_prolongation {d : ℕ}
    (U P Q V : Matrix (Fin d) (Fin d) ℂ)
    (hP_herm : P.IsHermitian) (hP_idem : P * P = P)
    (hQ_herm : Q.IsHermitian) (hQ_idem : Q * Q = Q)
    (h_ne : U * P * Q * V ≠ 0) :
    (∀ n : ℕ, U * (P * Q) ^ (n + 1) * V = U * (P * Q * P) ^ n * P * Q * V) ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀, U * (P * Q) ^ (n + 1) * V ≠ 0 :=
  alternating_proj_prolongation U P Q V hP_herm hP_idem hQ_herm hQ_idem h_ne

/-- **Pillar I.3 — Exact Maximal Spanning-Subset Bounds `1, 3, 24` for `h = 2, 3, 4`**:
    - `h = 2`: Universal spanning word `[0, 1]`, unique maximal subset `Finset.univ` (`card = 1`),
      no minimal all-way synergy;
    - `h = 3`: At most `3` maximal spanning subsets (`card ≤ 3`), minimal synergy order `r ≤ 3`;
    - `h = 4`: At most `24` maximal spanning subsets (`card ≤ 24`), minimal synergy order `r ≤ 24`. -/
theorem pillar1_exact_upper_bounds_two_three_four (r : ℕ) :
    (∀ {d₂ : Fin r → ℕ} (K₂ : (a : Fin r) → Experiment 2 (d₂ a)),
      (∀ a : Fin r, Matrix.trace (K₂ a 0 * K₂ a 1) ≠ 0) →
        IsSpanningWord [(0 : Fin 2), 1] ∧
        (∀ a : Fin r, matWordProd (K₂ a) [(0 : Fin 2), 1] ≠ 0) ∧
        (∀ D : Finset (Fin r), HasCommonSpanningWord K₂ D) ∧
        maximalSpanningSubsets K₂ = {Finset.univ} ∧
        (maximalSpanningSubsets K₂).card = 1 ∧
        ¬ IsMinimalAllWaySynergy K₂) ∧
    (∀ {d₃ : Fin r → ℕ} (K₃ : (a : Fin r) → Experiment 3 (d₃ a)),
      (∀ a : Fin r, IsValidExperiment (K₃ a)) →
        (maximalSpanningSubsets K₃).card ≤ 3 ∧
        (IsMinimalAllWaySynergy K₃ → r ≤ 3)) ∧
    (∀ {d₄ : Fin r → ℕ} (K₄ : (a : Fin r) → Experiment 4 (d₄ a)),
      (∀ a : Fin r, IsValidExperiment (K₄ a)) →
        (maximalSpanningSubsets K₄).card ≤ 24 ∧
        (IsMinimalAllWaySynergy K₄ → r ≤ 24)) :=
  ⟨fun K₂ hno => h2_universal_spanning_word K₂ hno,
   fun K₃ hV => h3_maximal_spanning_subsets_card_le_three K₃ hV,
   fun K₄ hV => h4_maximal_spanning_subsets_card_le_twentyfour K₄ hV⟩

/-- **Pillar I.4 — Five-Color Winding Invariant & Complete Quantum Realization for `h ≥ 5` (`∞`)**:
    1. Tridiagonal path Gram matrix `I + (1/4) A_path` is strictly positive definite for every `L`;
    2. Every lazy walk from color `0` to color `4` on `w_b = 0 (1 2 3)^b 4` (`b ≥ 1`) has exact
       invariant five-color directed winding `3b + 1`, so distinct `b₁ ≠ b₂` share no spanning word;
    3. Every downward-closed subset family `U ⊆ P(Fin r)` containing `∅` is realized by an explicit
       valid, pairwise non-orthogonal `h`-hypothesis quantum catalyst family for all `h ≥ 5`;
    4. Unbounded minimal `r`-way catalytic synergy exists for every `h ≥ 5` and every `r ≥ 1`. -/
theorem pillar1_h_ge_five_winding_and_complete_realization :
    (∀ L : ℕ, IsPD ((pathGramReal L).map Complex.ofReal)) ∧
    (∀ {b : ℕ}, 1 ≤ b →
      ∀ {ps : List (Fin (3 * b + 2))} (hps : ps ≠ []),
        IsLazyAdj ps →
        path5Color b (ps.head hps) = 0 →
        path5Color b (ps.getLast hps) = 4 →
        wordWinding (ps.map (path5Color b)) = (3 * b + 1 : ℤ)) ∧
    (∀ {b₁ b₂ : ℕ}, 1 ≤ b₁ → 1 ≤ b₂ →
      ∀ {w : List (Fin 5)}, IsSpanningWord w →
        matWordProd (pathColorExp (path5Color b₁)) w ≠ 0 →
        matWordProd (pathColorExp (path5Color b₂)) w ≠ 0 →
        b₁ = b₂) ∧
    (∀ {h : ℕ}, 5 ≤ h → ∀ (r : ℕ) (U : Finset (Finset (Fin r))),
      ∅ ∈ U →
      (∀ {D₁ D₂ : Finset (Fin r)}, D₁ ⊆ D₂ → D₂ ∈ U → D₁ ∈ U) →
        ∃ (d : Fin r → ℕ) (K : (a : Fin r) → Experiment h (d a)),
          (∀ a : Fin r, IsPairwiseNonOrthogonal (K a)) ∧
          (∀ D : Finset (Fin r), HasCommonSpanningWord K D ↔ D ∈ U)) ∧
    (∀ {h r : ℕ}, 5 ≤ h → 1 ≤ r →
      ∃ (d : Fin r → ℕ) (K : (a : Fin r) → Experiment h (d a)),
        (∀ a : Fin r, IsPairwiseNonOrthogonal (K a)) ∧
        IsMinimalAllWaySynergy K ∧
        r ≤ (maximalSpanningSubsets K).card) := by
  refine ⟨isPD_pathGram, ?_, ?_, ?_, ?_⟩
  · intro _ hb _ hps hadj hs he
    exact path5_walk_winding_eq_three_mul_add_one hb hps hadj hs he
  · intro _ _ hb₁ hb₂ _ hsp h₁ h₂
    exact disjoint_spanning_words_path5 hb₁ hb₂ hsp h₁ h₂
  · intro _ hh r U hemp hdn
    exact h_ge_five_complete_downward_closed_realization hh r U hemp hdn
  · intro _ _ hh hr
    exact h_ge_five_unbounded_minimal_synergy hh hr

/-! ## Pillar II Master Theorems: Near-Critical Root-Fidelity Stability & Design Rigidity -/

/-- **Pillar II.A — Quantitative Near-Critical Symmetric `2-(h, k, λ)` Design Rigidity**:
    With `γ_* = (k - 1)/(h - 1)` and `δ₀ = 1 / (256 h^9)` (`2 ≤ k < h`, `b ≤ h`), without assuming
    equal weights, rational weights, or design existence:
    1. Pairwise root-fidelity `≥ γ_* - δ₀` forces `b = h`, exact column support `k`, integrality
       `(h - 1) λ_int = k (k - 1)`, and symmetric `2-(h, k, λ_int)` design equations
       `Nᵀ N = N Nᵀ = (k - λ_int) I_h + λ_int J_h`;
    2. If `(h - 1) ∤ k (k - 1)` (in particular for `h = 5, k = 3`), no such table exists in
       `[γ_* - δ₀, 1]`;
    3. At exact critical threshold `γ_*` (`δ₀ = 0`), every positive entry equals `1 / k`, and
       conversely `(1 / k) • N` achieves exact root-fidelity `γ_*` for any symmetric design `N`. -/
theorem pillar2_near_critical_symmetric_design_rigidity :
    (∀ {h k b : ℕ}, 2 ≤ k → k < h → b ≤ h →
      ∀ (P : Matrix (Fin h) (Fin b) ℝ),
        IsBoundedSupportProbTable k P →
        (∀ i i' : Fin h, i ≠ i' →
          critGamma h k - stabilityRadius h ≤ rowRootFidelity P i i') →
        ∃ (hb_eq : b = h) (lam_int : ℕ),
          (∀ j : Fin b, (colPosSupport P j).card = k) ∧
          (h - 1) * lam_int = k * (k - 1) ∧
          IsSymmetricTwoDesign k lam_int
            ((supportIndicatorMat P).submatrix id (Fin.cast hb_eq.symm))) ∧
    (∀ {h k b : ℕ}, 2 ≤ k → k < h → b ≤ h → ¬ ((h - 1) ∣ k * (k - 1)) →
      ∀ (P : Matrix (Fin h) (Fin b) ℝ),
        IsBoundedSupportProbTable k P →
        ¬ (∀ i i' : Fin h, i ≠ i' →
            critGamma h k - stabilityRadius h ≤ rowRootFidelity P i i')) ∧
    (∀ {b : ℕ}, b ≤ 5 →
      ∀ (P : Matrix (Fin 5) (Fin b) ℝ),
        IsBoundedSupportProbTable 3 P →
        ¬ (∀ i i' : Fin 5, i ≠ i' →
            critGamma 5 3 - stabilityRadius 5 ≤ rowRootFidelity P i i')) ∧
    (∀ {h k b : ℕ}, 2 ≤ k → k < h → b ≤ h →
      ∀ (P : Matrix (Fin h) (Fin b) ℝ),
        IsBoundedSupportProbTable k P →
        (∀ i i' : Fin h, i ≠ i' → critGamma h k ≤ rowRootFidelity P i i') →
        ∃ (hb_eq : b = h) (lam_int : ℕ),
          IsSymmetricTwoDesign k lam_int
            ((supportIndicatorMat P).submatrix id (Fin.cast hb_eq.symm)) ∧
          ∀ (i : Fin h) (j : Fin b), 0 < P i j → P i j = 1 / (k : ℝ)) ∧
    (∀ {h k lam_int : ℕ}, 2 ≤ k → k < h →
      ∀ {N : Matrix (Fin h) (Fin h) ℝ}, IsSymmetricTwoDesign k lam_int N →
        IsBoundedSupportProbTable k ((1 / (k : ℝ)) • N) ∧
        ∀ i i' : Fin h, i ≠ i' → rowRootFidelity ((1 / (k : ℝ)) • N) i i' = critGamma h k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ hk hhk hbh P htab hfid
    exact near_critical_root_fidelity_rigidity hk hhk hbh P htab hfid
  · intro _ _ _ hk hhk hbh hnd P htab
    exact no_near_critical_table_of_not_dvd hk hhk hbh hnd P htab
  · intro _ hbh P htab
    exact no_near_critical_table_five_three hbh P htab
  · intro _ _ _ hk hhk hbh P htab hfid
    exact exact_critical_root_fidelity_uniform_weights hk hhk hbh P htab hfid
  · intro _ _ _ hk hhk _ hdes
    exact critical_prob_table_of_symmetric_two_design hk hhk hdes

/-- **Pillar II.B — Finite Projective Plane Specialization & Machine-Verified Fano Plane Witness**:
    1. When `h = q^2 + q + 1` and `k = q + 1` (`q ≥ 2`), `γ_* = 1 / (q + 1)` and symmetric
       `2-(h, q + 1, 1)` designs coincide with finite projective planes of order `q`;
    2. Any near-critical `(q^2 + q + 1) × b` (`b ≤ h`) table within `1 / (256 h^9)` of `1 / (q + 1)`
       forces `b = h` and an order-`q` finite projective plane support;
    3. At `q = 2` (`h = 7, k = 3, λ = 1, γ_* = 1 / 3`), the cyclic difference-set `{0, 1, 3} ⊂ ℤ/7ℤ`
       Fano plane yields an explicit `7 × 7` critical table verified in the Lean kernel. -/
theorem pillar2_projective_plane_and_fano_witness :
    (∀ {q h : ℕ}, 2 ≤ q → h = q ^ 2 + q + 1 →
      ∀ (N : Matrix (Fin h) (Fin h) ℝ), (∀ i j : Fin h, N i j = 0 ∨ N i j = 1) →
        critGamma h (q + 1) = 1 / ((q : ℝ) + 1) ∧
        (IsSymmetricTwoDesign (q + 1) 1 N ↔
          (IsFiniteProjectivePlane q (fun p L => N p L = 1) ∧
            ∀ L : Fin h, (Finset.univ.filter (fun p : Fin h => N p L = 1)).card = q + 1))) ∧
    (∀ {q h b : ℕ}, 2 ≤ q → h = q ^ 2 + q + 1 → b ≤ h →
      ∀ (P : Matrix (Fin h) (Fin b) ℝ),
        IsBoundedSupportProbTable (q + 1) P →
        (∀ i i' : Fin h, i ≠ i' →
          1 / ((q : ℝ) + 1) - stabilityRadius h ≤ rowRootFidelity P i i') →
        ∃ hb_eq : b = h,
          IsFiniteProjectivePlane q
            (fun p L => ((supportIndicatorMat P).submatrix id (Fin.cast hb_eq.symm)) p L = 1)) ∧
    (IsSymmetricTwoDesign 3 1 fanoDesignMat ∧
      IsFiniteProjectivePlane 2 (fun p L => fanoDesignMat p L = 1) ∧
      IsBoundedSupportProbTable 3 fanoCriticalTable ∧
      (∀ i i' : Fin 7, i ≠ i' → rowRootFidelity fanoCriticalTable i i' = 1 / 3) ∧
      critGamma 7 3 = 1 / 3) :=
  ⟨fun hq hh N h01 => projective_plane_iff_symmetric_two_design hq hh N h01,
   fun hq hh hbh P htab hfid => near_critical_projective_plane_rigidity hq hh hbh P htab hfid,
   fano_plane_critical_table_verified⟩

/-! ## Pillar III Master Theorems: Algorithmic Undecidability of 6-Hypothesis Catalysis -/

/-- **Pillar III.1 — Faithful Rational Embedding `F_2 ↪ SO(3, ℚ)` & `s`-Slot Frobenius Gadget**:
    1. Pythagorean `(3/5, 4/5)` rotations induce injective homomorphisms `F_2 ↪ SO(3, ℚ)`,
       `F_2 × F_2 ↪ SO(6, ℚ)`, and `F_2 × F_2 ↪ SO(6, ℝ)`;
    2. On `E = (ℝ^{6×6})^{⊕ s} ⊕ ℝ^2`, every `slotOp σ M` satisfies `⟨u, slotOp σ M v⟩ = -6` when
       `σ 0 ≠ 0` and `Tr((M 0) Tᵀ) - 6 = -(1/2) ‖M 0 - T‖_F^2` when `σ 0 = 0`;
    3. Across `U ∈ ⟨A, B⟩`, `(∃ U ∈ ⟨A, B⟩, ⟨u, U v⟩ = 0) ↔ T ∈ ⟨g_0, ..., g_{s-1}⟩`, while
       `⟨u, U v⟩ ≤ 0`, `⟨u, U u⟩ ≥ 3 > 0`, and `⟨v, U v⟩ ≥ 7 > 0`. -/
theorem pillar3_f2_embedding_and_frobenius_gadget :
    Function.Injective f2ToSO3 ∧
    Function.Injective f2ProdToSO6 ∧
    Function.Injective f2ProdToSO6Real ∧
    (∀ {s : ℕ} (hs : 1 ≤ s) (σ : Equiv.Perm (Fin s))
        (M : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ),
      uVec s ⬝ᵥ ((slotOp σ M).mat *ᵥ vVec s T) =
        if σ ⟨0, hs⟩ = ⟨0, hs⟩ then
          -(1 / 2 : ℝ) * ∑ r : Fin 6, ∑ c : Fin 6, ((M ⟨0, hs⟩).mat r c - T.mat r c) ^ 2
        else -6) ∧
    (∀ {s : ℕ}, 1 ≤ s → ∀ (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ),
      ((∃ U ∈ gadgetSubgroup g, uVec s ⬝ᵥ (U.mat *ᵥ vVec s T) = 0) ↔
        T ∈ Subgroup.closure (Set.range g)) ∧
      (∀ U ∈ gadgetSubgroup g,
        uVec s ⬝ᵥ (U.mat *ᵥ vVec s T) ≤ 0 ∧
        (3 : ℝ) ≤ uVec s ⬝ᵥ (U.mat *ᵥ uVec s) ∧
        (7 : ℝ) ≤ vVec s T ⬝ᵥ (U.mat *ᵥ vVec s T))) := by
  refine ⟨f2ToSO3_injective, f2ProdToSO6_injective, f2ProdToSO6Real_injective, ?_, ?_⟩
  · intro s hs σ M T
    rw [dot_uVec_slotOp_vVec hs σ M T, trace_mul_transpose_sub_six_eq_neg_half_frob]
  · intro s hs g T
    exact slot_frobenius_zero_amplitude_iff hs g T

/-- **Pillar III.2 — Six-Hypothesis Universal Quantum Catalytic Comparison Undecidability Master**:
    Strict positive definiteness of the `(144 s + 10) × (144 s + 10)` 6-block Gram matrix
    (`z = 1/100`), bi-directional equivalence between universal 6-hypothesis auxiliary-catalyst
    equivalence and non-membership `w ∉ H` in `F_2 × F_2`, single-use non-gain `[0, 5, 1, 2, 3, 4]`,
    separating straight-line path auxiliary `J`, fixed rational task `(X_*, Y_*)` `> 32×` rate
    jump (`6^6 A^5 B < S^{192}`), and computable Boolean decision reduction to Mihailova's
    finitely generated subgroup membership problem in `F_2 × F_2`. -/
theorem pillar3_six_hypothesis_undecidability_master {s : ℕ} (hs : 1 ≤ s)
    (genWords : Fin s → FreeGroup Bool × FreeGroup Bool) :
    (∀ (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ),
      IsPD ((sixBlockGramReal g T).map Complex.ofReal)) ∧
    (∀ w : FreeGroup Bool × FreeGroup Bool,
      (UniversalAuxSpanningEquiv (catalystOfF2ProdWord hs genWords w) ↔
        w ∉ f2ProdSubgroup genWords) ∧
      (UniversalAuxActiveSubsetEquiv (catalystOfF2ProdWord hs genWords w) ↔
        w ∉ f2ProdSubgroup genWords)) ∧
    ((∀ w : FreeGroup Bool × FreeGroup Bool,
        IsPairwiseNonOrthogonal (catalystOfF2ProdWord hs genWords w) ∧
        IsSpanningWord ([0, 5, 1, 2, 3, 4] : List (Fin 6)) ∧
        matWordProd (catalystOfF2ProdWord hs genWords w) ([0, 5, 1, 2, 3, 4] : List (Fin 6)) ≠ 0 ∧
        HasSpanningWord (catalystOfF2ProdWord hs genWords w)) ∧
      (∀ w : FreeGroup Bool × FreeGroup Bool,
        w ∉ f2ProdSubgroup genWords →
          (∀ u : List (Fin 6), matWordProd (catalystOfF2ProdWord hs genWords w) u ≠ 0) ∧
          UniversalAuxActiveSubsetEquiv (catalystOfF2ProdWord hs genWords w) ∧
          UniversalAuxSpanningEquiv (catalystOfF2ProdWord hs genWords w)) ∧
      (∀ w : FreeGroup Bool × FreeGroup Bool,
        w ∈ f2ProdSubgroup genWords →
          ∃ (d_J : ℕ) (J : Experiment 6 d_J),
            IsPairwiseNonOrthogonal J ∧
            HasSpanningWord J ∧
            HasSpanningWord (trivialOneDimExp 6 ⊗ₑ J) ∧
            ¬ HasSpanningWord (catalystOfF2ProdWord hs genWords w ⊗ₑ J)) ∧
      (IsFaithfulExperiment fixedTaskSource ∧
        IsFaithfulExperiment fixedTaskTarget ∧
        (6 : ℝ) ^ 6 * task6A ^ 5 * task6B < task6S ^ 192 ∧
        (∀ {n m : ℕ}, 0 < n →
          ExactConvertible (expTensorPow fixedTaskSource n) (expTensorPow fixedTaskTarget m) →
            (m : ℝ) / (n : ℝ) < 1 / 32) ∧
        (∀ k : Fin 6, ∃ Φ : CPTPMap 7 6,
          ∀ i : Fin 6, i ≠ k → Φ.apply (fixedTaskSource i) = fixedTaskTarget i) ∧
        CatalyticConvertible fixedTaskSource fixedTaskTarget) ∧
      (∀ (decideUniversalEquiv : SOGroup 6 ℚ → Bool),
        (∀ T_q : SOGroup 6 ℚ,
          decideUniversalEquiv T_q = true ↔
            UniversalAuxSpanningEquiv
              (sixBlockExp hs (fun j => f2ProdToSO6Real (genWords j))
                (SOGroup.ratToReal T_q))) →
        ∀ w : FreeGroup Bool × FreeGroup Bool,
          ((!(decideUniversalEquiv (f2ProdToSO6 w))) = true) ↔
            w ∈ f2ProdSubgroup genWords)) :=
  ⟨fun g T => isPD_sixBlockGram hs g T,
   fun w => catalystOfF2ProdWord_universalEquiv_iff_notMem hs genWords w,
   six_hyp_universal_catalysis_undecidability_reduction hs genWords⟩

end MultiHypCatalysis
