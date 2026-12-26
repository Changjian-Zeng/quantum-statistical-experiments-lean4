module

public import SchurWeylBlock

/-!
# Master Export Module: Full-Source Schur-Weyl Multiplicity-Block Extraction and Single-Sector Obstructions

This top-level synthesis module exports the complete suite of machine-checked main theorems across
all three pillars of the `SchurWeylBlock` formalization under `namespace SchurWeylBlock.Master`:

- **Pillar I (`SchurWeylBlock.SingleSectorObstruction`)**:
  1. `master_pillar_I_gl2_sym2_alt2_decomposition`: Explicit `GL₂(ℂ)` isometric intertwiners
     `V_Sym2` (`Sym² ℂ²`, 3D) and `V_Alt2` (`Λ² ℂ²`, 1D), orthogonality and `3 + 1 = 4`
     completeness, genuine representations `piSym2` and `piAlt2 = det • I₁`, intertwining,
     multiplicativity, and preservation of `IsHermitian`, `IsPSD`, and `IsPosDef`;
  2. `master_pillar_I_single_sector_partial_trace_distortion`: Exact single-intertwiner partial-trace
     formula `Tr₂(V_Sym2 piSym2(diag(a, b)) V_Sym2ᴴ) = diag(a² + ab/2, ab/2 + b²)`, scalar
     proportionality to `diag(a, b)` (`a, b > 0`) **if and only if** `a = b`, explicit `diag(2, 1) ↦ diag(5, 2)`
     distortion (`5/2 ≠ 2/1`), and universal two-branch full-source recovery
     `Tr₂(V_Sym2 piSym2(X) V_Sym2ᴴ + V_Alt2 piAlt2(X) V_Alt2ᴴ) = Tr₂(X ⊗ X) = (Tr X) X`;
  3. `master_pillar_I_fixed_source_seven_posdef_duality` and
     `master_pillar_I_fixed_source_cp_impossibility`: Seven strictly positive-definite `2 × 2`
     Hermitian witnesses `X₀..X₃, D₁..D₃` colliding at `diag(4, 5, 4)` in `Sym²(ℂ²)` with singlet
     determinant mismatch `3 ≠ 5`, ruling out any `ℂ`-linear map or finite-Kraus completely positive
     map extracting `s • (X ⊗ X)` (`Fin 2 × Fin 2` and `Fin 4`) or `s * det(X)` from `piSym2(X)`
     across `X ≻ 0` for any `s ≠ 0`.

- **Pillar II (`SchurWeylBlock.FullSourceEquivariantCP`)**:
  1. `master_pillar_II_simultaneous_equivariant_extraction`: Universal full-sample and binary-pair
     (`X = P, Q`) exact bipartite output `B_s(R(X)) = s • (π_μ(X) ⊗ π_ν(X))` under `N_β ≥ 1` on
     active sectors `l_β > 0`;
  2. `master_pillar_II_adjoint_effect_and_unit_multiplicity_subunital`: Exact adjoint identity formula
     `B_s*(I) = ∑_β (s l_β / N_β) Π_β^src`, self-adjoint idempotent orthogonal projections
     `∑_β Π_β^src ≼ I`, Loewner dominance `0 ≼ B_s*(I) ≼ η • I` whenever `s l_β ≤ η N_β` (`l_β > 0`),
     and unconditional strict feasibility `∃ s > 0` for every `η > 0` from `N_β ≥ 1` alone;
  3. `master_pillar_II_cofactor_weighted_partial_trace_cp`: Exact cofactor-weighted partial-trace
     scaling `Tr_ν((I ⊗ M) B_s(R(X))) = (s Tr(π_ν(X) M)) • π_μ(X)` and composite `KrausCPMap`
     dominance bound `0 ≼ Φ_M*(I) ≼ η • I` for `0 ≼ M ≼ I`;
  4. `master_pillar_II_selfadjoint_commutativity_preservation`: Reducing-subspace adjoint
     intertwining `J_{β,r}ᴴ R(Q) = π_β(Q) J_{β,r}ᴴ`, `[Π_β^src, R(Q)] = 0`, and full pullback
     commutativity `[B_s*(I ⊗ M), R(Q)] = 0` whenever `[M, π_ν(Q)] = 0` (from Hermiticity at `Q`
     alone, without unitarity or invertibility);
  5. `master_pillar_II_multibranch_instrument_cptp_completion`: Multi-branch Loewner dominance
     `0 ≼ E_tot ≼ I` and reference commutativity under `∑_k η_k ≤ 1`, plus explicit trace-preserving
     `CPTP` completion via the residual PSD effect `I - E_tot ≽ 0`.

- **Pillar III (`SchurWeylBlock.ConcreteGL2AndGL3` & `SchurWeylBlock.ConcreteSchurMultiplicity`)**:
  1. `master_pillar_III_gl2_nine_to_eight_simultaneous_extraction` and
     `master_pillar_III_gl2_noncommuting_posdef_witness`: Unconditional unit-scale (`s = 1`)
     2-Kraus `9D → 8D` CP extraction `(Sym² ℂ²)^{⊗ 2} → Sym³ ℂ² ⊗ ℂ²` for every pair `(P, Q) ∈ M₂(ℂ)²`,
     exact dark-singlet adjoint effect `B_{9→8}*(I₈) = I₉ - Ψ_{(2,2)} Ψ_{(2,2)}ᴴ ≼ I₉`, and explicit
     strictly positive-definite non-commuting witness pair `(P₀, Q₀)` (`[P₀, Q₀] ≠ 0`);
  2. `master_pillar_III_gl3_universal_bialternant_and_weyl_dimension` and
     `master_pillar_III_gl3_sym2_cube_multiplicity_positivity_and_dimensions`: Genuine three-row
     SSYT Schur polynomials `schurPoly3`, universal bialternant identity `Δ · s_λ = A_{(λ₁+2, λ₂+1, λ₃)}`,
     universal Weyl dimension formula `s_λ(1,1,1) = |SSYT3 λ| = (λ₁-λ₂+1)(λ₁-λ₃+2)(λ₂-λ₃+1)/2`,
     exact 7-sector decomposition of `h₂(x₀,x₁,x₂)³` with unique strictly positive multiplicities
     `(1, 2, 3, 1, 1, 2, 1)` (`∀ λ, |λ| = 6 → N₃(λ) ≥ 1`), irreducible dimensions
     `(28, 35, 27, 10, 10, 8, 1)`, and complete dimension conservation `216 = 6³`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace SchurWeylBlock.Master

open Matrix BigOperators MvPolynomial SchurWeylBlock
open SchurWeylBlock.SingleSectorObstruction
open SchurWeylBlock.FullSourceEquivariantCP
open SchurWeylBlock.ConcreteSchurMultiplicity
open SchurWeylBlock.ConcreteGL2AndGL3
open scoped ComplexConjugate

/-! ## 1. Pillar I Master Theorems: Single-Sector Distortion and Fixed-Source Impossibility -/

/-- **Master Theorem I.1 (`GL₂(ℂ)` Symmetric-Square & Antisymmetric-Singlet Isometric Decomposition)**:
Orthogonality, completeness (`I₃`, `I₁`, `I₄`), representation intertwining, multiplicativity,
and positivity preservation (`IsHermitian`, `IsPSD`, `IsPosDef`) for `piSym2` and `piAlt2`. -/
theorem master_pillar_I_gl2_sym2_alt2_decomposition :
    (V_Sym2ᴴ * V_Sym2 = (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
    (V_Alt2ᴴ * V_Alt2 = (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
    (V_Sym2ᴴ * V_Alt2 = (0 : Matrix (Fin 3) (Fin 1) ℂ)) ∧
    (V_Sym2 * V_Sym2ᴴ + V_Alt2 * V_Alt2ᴴ = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ∧
    (V_Sym2_fin4 * V_Sym2_fin4ᴴ + V_Alt2_fin4 * V_Alt2_fin4ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, piAlt2 X = X.det • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, (X ⊗ₘ X) * V_Sym2 = V_Sym2 * piSym2 X) ∧
    (∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, piSym2 (X * Y) = piSym2 X * piSym2 Y) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.IsHermitian → (piSym2 X).IsHermitian) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPSD X → IsPSD (piSym2 X)) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPosDef X → IsPosDef (piSym2 X)) :=
  ⟨V_Sym2_isometry,
   V_Alt2_isometry,
   V_Sym2_orth_Alt2,
   V_Sym2_Alt2_complete,
   V_Sym2_Alt2_complete_fin4,
   piAlt2_eq_det,
   piSym2_intertwine,
   piSym2_mul,
   fun _ h => piSym2_isHermitian h,
   fun _ h => piSym2_isPSD h,
   fun _ h => piSym2_isPosDef h⟩

/-- **Master Theorem I.2 (Single-Intertwiner Partial-Trace Distortion & Full-Source Two-Branch Recovery)**:
Single-sector `Sym²(ℂ²)` partial-trace formula `diag(a² + ab/2, ab/2 + b²)`, proportionality
characterization (`↔ a = b` for `a, b > 0`), benchmark distortion `diag(2, 1) ↦ diag(5, 2)`,
antisymmetric branch complement `diag(ab/2, ab/2)`, and universal recovery `Tr₂(X ⊗ X) = (Tr X) X`. -/
theorem master_pillar_I_single_sector_partial_trace_distortion :
    (∀ a b : ℝ,
      partialTraceRight (V_Sym2 * piSym2 (diag2 a b) * V_Sym2ᴴ) =
        diag2 (a ^ 2 + a * b / 2) (a * b / 2 + b ^ 2)) ∧
    (∀ {a b : ℝ}, 0 < a → 0 < b →
      ((∃ c : ℂ, partialTraceRight (V_Sym2 * piSym2 (diag2 a b) * V_Sym2ᴴ) = c • diag2 a b) ↔
        a = b)) ∧
    (partialTraceRight (V_Sym2 * piSym2 (diag2 2 1) * V_Sym2ᴴ) = diag2 5 2 ∧
      ((5 : ℝ) / 2 ≠ 2 / 1) ∧
      ¬∃ c : ℂ, partialTraceRight (V_Sym2 * piSym2 (diag2 2 1) * V_Sym2ᴴ) = c • diag2 2 1) ∧
    (∀ a b : ℝ,
      partialTraceRight (V_Alt2 * piAlt2 (diag2 a b) * V_Alt2ᴴ) =
        diag2 (a * b / 2) (a * b / 2)) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      partialTraceRight (V_Sym2 * piSym2 X * V_Sym2ᴴ + V_Alt2 * piAlt2 X * V_Alt2ᴴ) =
        partialTraceRight (X ⊗ₘ X) ∧
      partialTraceRight (X ⊗ₘ X) = X.trace • X) :=
  ⟨singleSector_partialTrace_diag,
   fun ha hb => singleSector_partialTrace_proportional_iff ha hb,
   singleSector_partialTrace_two_one_distortion,
   antisymSector_partialTrace_diag,
   fullSource_twoBranch_partialTrace_recovery⟩

/-- **Master Theorem I.3 (Seven Positive-Definite Witness Collision & Singlet Determinant Mismatch)**:
All seven `2 × 2` matrices `X₀..X₃, D₁..D₃` are strictly `IsPosDef`, collide at `diag(4, 5, 4)`
under `piSym2`, and disagree (`3 ≠ 5`) under the antisymmetric singlet determinant reading. -/
theorem master_pillar_I_fixed_source_seven_posdef_duality :
    (IsPosDef X0 ∧ IsPosDef X1 ∧ IsPosDef X2 ∧ IsPosDef X3 ∧
      IsPosDef D1 ∧ IsPosDef D2 ∧ IsPosDef D3) ∧
    (((1 : ℂ) / 4) • (piSym2 X0 + piSym2 X1 + piSym2 X2 + piSym2 X3) =
      Matrix.diagonal ![(4 : ℂ), 5, 4]) ∧
    (((13 : ℂ) / 8) • piSym2 D1 - ((1 : ℂ) / 4) • piSym2 D2 - ((1 : ℂ) / 4) • piSym2 D3 =
      Matrix.diagonal ![(4 : ℂ), 5, 4]) ∧
    (((1 : ℂ) / 4) * (X0.det + X1.det + X2.det + X3.det) = 3) ∧
    (((13 : ℂ) / 8) * D1.det - ((1 : ℂ) / 4) * D2.det - ((1 : ℂ) / 4) * D3.det = 5) :=
  ⟨sevenWitnesses_all_isPosDef,
   sevenWitness_piSym2_lhs,
   sevenWitness_piSym2_rhs,
   sevenWitness_det_lhs,
   sevenWitness_det_rhs⟩

/-- **Master Theorem I.4 (Unconditional Fixed-Source `Sym²(ℂ²)` Linear & Kraus-CP Impossibility)**:
For every `s ≠ 0`, neither `s • (X ⊗ X)` (on `Fin 2 × Fin 2` or `Fin 4`) nor `s * det(X)` can be
extracted from `piSym2(X)` across the strictly positive-definite cone `X ≻ 0` by any `ℂ`-linear map
or any finite-Kraus completely positive map. -/
theorem master_pillar_I_fixed_source_cp_impossibility {s : ℂ} (hs : s ≠ 0) :
    (¬∃ B : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPosDef X → B (piSym2 X) = s • (X ⊗ₘ X)) ∧
    (¬∃ Φ : KrausCPMap (Fin 3) (Fin 2 × Fin 2),
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPosDef X → Φ.apply (piSym2 X) = s • (X ⊗ₘ X)) ∧
    (¬∃ B : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPosDef X → B (piSym2 X) = s • tensorSqFin4 X) ∧
    (¬∃ Φ : KrausCPMap (Fin 3) (Fin 4),
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPosDef X → Φ.apply (piSym2 X) = s • tensorSqFin4 X) ∧
    (¬∃ L : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ,
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPosDef X → L (piSym2 X) = s * X.det) ∧
    (¬∃ Φ : KrausCPMap (Fin 3) (Fin 1),
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPosDef X → Φ.apply (piSym2 X) = s • piAlt2 X) :=
  ⟨no_linear_fullTensor_extraction_on_posDef hs,
   no_krausCP_fullTensor_extraction_on_posDef hs,
   no_linear_fullTensor_extraction_fin4_on_posDef hs,
   no_krausCP_fullTensor_extraction_fin4_on_posDef hs,
   no_linear_det_extraction_on_posDef hs,
   no_krausCP_det_extraction_on_posDef hs⟩

/-! ## 2. Pillar II Master Theorems: Full-Source Schur-Weyl Multiplicity-Block Extraction -/

/-- **Master Theorem II.1 (Universal Full-Sample & Binary-Pair Simultaneous Bipartite Extraction)**:
Under `EquivariantBlockExtractionData` (requiring only `N_β ≥ 1` on active sectors `l_β > 0`),
`B_s = D.blockExtractCP s` outputs `s • (π_μ(X) ⊗ π_ν(X))` simultaneously for all `X ∈ D.Sample`. -/
theorem master_pillar_II_simultaneous_equivariant_extraction
    (D : EquivariantBlockExtractionData) {s : ℝ} (hs : 0 ≤ s) :
    (∀ X : D.Sample,
      (D.blockExtractCP s).apply (D.R X) = (s : ℂ) • (D.pi_mu X ⊗ₘ D.pi_nu X)) ∧
    (∀ P Q : D.Sample,
      (D.blockExtractCP s).apply (D.R P) = (s : ℂ) • (D.pi_mu P ⊗ₘ D.pi_nu P) ∧
      (D.blockExtractCP s).apply (D.R Q) = (s : ℂ) • (D.pi_mu Q ⊗ₘ D.pi_nu Q)) :=
  ⟨D.blockExtractCP_apply_source hs, D.blockExtractCP_simultaneous_pair hs⟩

/-- **Master Theorem II.2 (Exact Adjoint Effect Formula & `N_β ≥ 1` Loewner Dominance Sufficiency)**:
Exact adjoint expansion `B_s*(I) = ∑_β (s l_β / N_β) Π_β^src`, pairwise orthogonal self-adjoint
idempotent source projections obeying `∑_β Π_β^src ≼ I`, Loewner dominance `0 ≼ B_s*(I) ≼ η • I`,
and unconditional existence of `s > 0` for every `η > 0`. -/
theorem master_pillar_II_adjoint_effect_and_unit_multiplicity_subunital
    (D : EquivariantBlockExtractionData) :
    (∀ β : D.Sector,
      (D.srcSectorProj β).IsHermitian ∧
      D.srcSectorProj β * D.srcSectorProj β = D.srcSectorProj β) ∧
    (∀ {β₁ β₂ : D.Sector}, β₁ ≠ β₂ → D.srcSectorProj β₁ * D.srcSectorProj β₂ = 0) ∧
    LoewnerLE D.totalSrcProj 1 ∧
    (∀ {s : ℝ}, 0 ≤ s →
      (D.blockExtractCP s).dual 1 =
        ∑ β : D.Sector, (((s * (D.l_mult β : ℝ) / (D.N_mult β : ℝ) : ℝ) : ℂ)) • D.srcSectorProj β) ∧
    (∀ {s η : ℝ}, 0 ≤ s → 0 ≤ η →
      (∀ β : D.Sector, 0 < D.l_mult β → s * (D.l_mult β : ℝ) ≤ η * (D.N_mult β : ℝ)) →
      LoewnerLE 0 ((D.blockExtractCP s).dual 1) ∧
      LoewnerLE ((D.blockExtractCP s).dual 1) ((η : ℂ) • 1)) ∧
    (∀ {η : ℝ}, 0 < η →
      ∃ s : ℝ, 0 < s ∧ s ≤ η ∧
        LoewnerLE 0 ((D.blockExtractCP s).dual 1) ∧
        LoewnerLE ((D.blockExtractCP s).dual 1) ((η : ℂ) • 1)) :=
  ⟨fun β => ⟨D.srcSectorProj_isHermitian β, D.srcSectorProj_idempotent β⟩,
   fun hne => D.srcSectorProj_orth hne,
   D.totalSrcProj_le_one,
   fun hs => D.blockExtractCP_dual_one hs,
   fun hs hη hdom => D.blockExtractCP_subunital_bound hs hη hdom,
   fun hη => D.exists_pos_scale_satisfying_subunital hη⟩

/-- **Master Theorem II.3 (Cofactor-Weighted Partial-Trace Proportionality & Composite CP Subunitality)**:
For arbitrary `M ∈ M_{d_ν}(ℂ)`, `Tr_ν((I ⊗ M) B_s(R(X))) = (s Tr(π_ν(X) M)) • π_μ(X)`; moreover,
whenever `0 ≼ M ≼ I`, `weightedBlockExtractCP` is a genuine `KrausCPMap` obeying `0 ≼ Φ_M*(I) ≼ η • I`. -/
theorem master_pillar_II_cofactor_weighted_partial_trace_cp
    (D : EquivariantBlockExtractionData) {s η : ℝ}
    (hs : 0 ≤ s) (hη : 0 ≤ η)
    (hdom : ∀ β : D.Sector, 0 < D.l_mult β → s * (D.l_mult β : ℝ) ≤ η * (D.N_mult β : ℝ)) :
    (∀ (M : Matrix D.d_nu D.d_nu ℂ) (X : D.Sample),
      partialTraceRight (((1 : Matrix D.d_mu D.d_mu ℂ) ⊗ₘ M) *
          (D.blockExtractCP s).apply (D.R X)) =
        ((s : ℂ) * (D.pi_nu X * M).trace) • D.pi_mu X) ∧
    (∀ {M : Matrix D.d_nu D.d_nu ℂ} (hM_psd : IsPSD M), LoewnerLE M 1 →
      (∀ X : D.Sample,
        (D.weightedBlockExtractCP s hM_psd).apply (D.R X) =
          ((s : ℂ) * (D.pi_nu X * M).trace) • D.pi_mu X) ∧
      LoewnerLE 0 ((D.weightedBlockExtractCP s hM_psd).dual 1) ∧
      LoewnerLE ((D.weightedBlockExtractCP s hM_psd).dual 1) ((η : ℂ) • 1)) :=
  ⟨fun M X => D.cofactor_weighted_partialTrace_identity hs M X,
   fun hM_psd hM_le => D.weightedBlockExtractCP_output_and_subunital hs hη hdom hM_psd hM_le⟩

/-- **Master Theorem II.4 (Reducing-Subspace Adjoint Intertwining & Reference-State Commutativity)**:
Assuming only Hermiticity at the reference point `Q` (no unitarity or invertibility assumed),
`J_{β,r}ᴴ R(Q) = π_β(Q) J_{β,r}ᴴ`, `[Π_β^src, R(Q)] = 0`, `[B_s*(I), R(Q)] = 0`, and
`[B_s*(I ⊗ M), R(Q)] = 0` for every cofactor `M` commuting with `π_ν(Q)`. -/
theorem master_pillar_II_selfadjoint_commutativity_preservation
    (D : EquivariantBlockExtractionData) {s : ℝ} (hs : 0 ≤ s) {Q : D.Sample}
    (hRQ : (D.R Q).IsHermitian)
    (hMuQ : (D.pi_mu Q).IsHermitian)
    (hNuQ : (D.pi_nu Q).IsHermitian) :
    (∀ (β : D.Sector) (r : Fin (D.N_mult β)),
      (D.J β r)ᴴ * D.R Q = D.pi_sector β Q * (D.J β r)ᴴ) ∧
    (∀ β : D.Sector, D.srcSectorProj β * D.R Q = D.R Q * D.srcSectorProj β) ∧
    ((D.blockExtractCP s).dual 1 * D.R Q = D.R Q * (D.blockExtractCP s).dual 1) ∧
    (∀ M : Matrix D.d_nu D.d_nu ℂ, M * D.pi_nu Q = D.pi_nu Q * M →
      (D.blockExtractCP s).dual ((1 : Matrix D.d_mu D.d_mu ℂ) ⊗ₘ M) * D.R Q =
        D.R Q * (D.blockExtractCP s).dual ((1 : Matrix D.d_mu D.d_mu ℂ) ⊗ₘ M)) :=
  ⟨D.source_adjoint_intertwine_ref hRQ,
   D.srcSectorProj_commute_ref hRQ,
   D.dual_one_commute_ref hs hRQ,
   D.pullback_effect_commute_ref s hRQ hMuQ hNuQ⟩

/-- **Master Theorem II.5 (Multi-Branch Subunital Bound & Exact Trace-Preserving `CPTP` Completion)**:
Aggregate Loewner dominance `0 ≼ E_tot ≼ I`, residual PSD effect `1 - E_tot ≽ 0`, reference-state
commutativity under `∑_k η_k ≤ 1`, and faithful trace-preserving `CPTP` instrument completion. -/
theorem master_pillar_II_multibranch_instrument_cptp_completion
    {Branch D_src d_res : Type}
    [Fintype Branch] [DecidableEq Branch]
    [Fintype D_src] [DecidableEq D_src]
    [Fintype d_res] [DecidableEq d_res]
    {d_out : Branch → Type} [∀ k, Fintype (d_out k)] [∀ k, DecidableEq (d_out k)]
    (Φ : ∀ k : Branch, KrausCPMap D_src (d_out k))
    (η : Branch → ℝ)
    (hdom : ∀ k : Branch, LoewnerLE ((Φ k).dual 1) ((η k : ℂ) • 1))
    (hsum_le : ∑ k : Branch, η k ≤ 1)
    (R_Q : Matrix D_src D_src ℂ)
    (hcomm : ∀ k : Branch, (Φ k).dual 1 * R_Q = R_Q * (Φ k).dual 1)
    {ρ₀ : Matrix d_res d_res ℂ} (hρ₀ : IsPSD ρ₀) (htr₀ : ρ₀.trace = 1) :
    let E_tot : Matrix D_src D_src ℂ := ∑ k : Branch, (Φ k).dual 1
    LoewnerLE 0 E_tot ∧
      LoewnerLE E_tot 1 ∧
      E_tot * R_Q = R_Q * E_tot ∧
      (1 - E_tot) * R_Q = R_Q * (1 - E_tot) ∧
      ∃ Ψ : KrausCPMap D_src ((Σ k : Branch, d_out k) ⊕ d_res),
        Ψ.dual 1 = 1 ∧
        Ψ.IsTracePreserving ∧
        (∀ (k₀ : Branch) (A : Matrix D_src D_src ℂ),
          (blockEmbedMatrix d_out k₀)ᴴ *
            ((sumInlMatrix (Σ k : Branch, d_out k) d_res)ᴴ *
              Ψ.apply A *
              sumInlMatrix (Σ k : Branch, d_out k) d_res) *
            blockEmbedMatrix d_out k₀ = (Φ k₀).apply A) ∧
        (∀ A : Matrix D_src D_src ℂ,
          (sumInrMatrix (Σ k : Branch, d_out k) d_res)ᴴ *
            Ψ.apply A *
            sumInrMatrix (Σ k : Branch, d_out k) d_res =
          ((1 - E_tot) * A).trace • ρ₀) := by
  intro E_tot
  rcases multiBranch_total_subunital_and_commute Φ η hdom hsum_le R_Q hcomm with
    ⟨h0, h1, hRes, hc1, hc2⟩
  rcases completedInstrumentCPTP_isTracePreserving_and_faithful Φ hRes hρ₀ htr₀ with
    ⟨hdual, hTP, hfaith, hres_out⟩
  exact ⟨h0, h1, hc1, hc2, completedInstrumentCPTP Φ hRes hρ₀, hdual, hTP, hfaith, hres_out⟩

/-! ## 3. Pillar III Master Theorems: `GL₂` (`9D → 8D`) Extraction & `GL₃` Strict Multiplicity Positivity -/

/-- **Master Theorem III.1 (`GL₂` `9D → 8D` Full-Scale Simultaneous Two-Sector CP Extraction)**:
Explicit `9 = 5 + 3 + 1` source and `8 = 5 + 3` target CG decompositions, unit-scale (`s = 1`)
2-Kraus completely positive extraction `(piSym2 X)^{⊗ 2} ↦ piSym3 X ⊗ X` for every pair `(P, Q)`,
and exact dark-singlet adjoint effect `B_{9→8}*(I₈) = I₉ - Ψ_{(2,2)} Ψ_{(2,2)}ᴴ ≼ I₉`. -/
theorem master_pillar_III_gl2_nine_to_eight_simultaneous_extraction
    (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    (J_40 * J_40ᴴ + J_31 * J_31ᴴ + Psi_22 * Psi_22ᴴ =
      (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)) ∧
    (W_40 * W_40ᴴ + W_31 * W_31ᴴ =
      (1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ)) ∧
    gl2NineToEightCP.apply (piSym2 P ⊗ₘ piSym2 P) = piSym3 P ⊗ₘ P ∧
    gl2NineToEightCP.apply (piSym2 Q ⊗ₘ piSym2 Q) = piSym3 Q ⊗ₘ Q ∧
    gl2TwoKrausCP.apply (piSym2 P ⊗ₘ piSym2 P) = piSym3 P ⊗ₘ P ∧
    gl2TwoKrausCP.apply (piSym2 Q ⊗ₘ piSym2 Q) = piSym3 Q ⊗ₘ Q ∧
    gl2NineToEightCP.dual 1 = 1 - Psi_22 * Psi_22ᴴ ∧
    LoewnerLE 0 (gl2NineToEightCP.dual 1) ∧
    LoewnerLE (gl2NineToEightCP.dual 1) 1 :=
  ⟨gl2_source_nine_complete,
   gl2_target_eight_complete,
   (gl2NineToEight_full_extraction_and_effect P Q).1,
   (gl2NineToEight_full_extraction_and_effect P Q).2.1,
   (gl2NineToEight_full_extraction_and_effect P Q).2.2.1,
   (gl2NineToEight_full_extraction_and_effect P Q).2.2.2.1,
   (gl2NineToEight_full_extraction_and_effect P Q).2.2.2.2.1,
   (gl2NineToEight_full_extraction_and_effect P Q).2.2.2.2.2.1,
   (gl2NineToEight_full_extraction_and_effect P Q).2.2.2.2.2.2⟩

/-- **Master Theorem III.2 (`GL₂` `9D → 8D` Strictly Positive-Definite Non-Commuting Witness Pair)**:
Explicit strictly positive-definite pair `(P₀, Q₀)` with `[P₀, Q₀] ≠ 0` simultaneously extracted
at full unit scale `s = 1` with reference-state commutativity preservation `[B*(I₄ ⊗ M), R(Q₀)] = 0`. -/
theorem master_pillar_III_gl2_noncommuting_posdef_witness :
    IsPosDef P0_witness ∧
    IsPosDef Q0_witness ∧
    (P0_witness * Q0_witness ≠ Q0_witness * P0_witness) ∧
    gl2NineToEightCP.apply (piSym2 P0_witness ⊗ₘ piSym2 P0_witness) =
      piSym3 P0_witness ⊗ₘ P0_witness ∧
    gl2NineToEightCP.apply (piSym2 Q0_witness ⊗ₘ piSym2 Q0_witness) =
      piSym3 Q0_witness ⊗ₘ Q0_witness ∧
    gl2NineToEightCP.dual 1 = 1 - Psi_22 * Psi_22ᴴ ∧
    LoewnerLE 0 (gl2NineToEightCP.dual 1) ∧
    LoewnerLE (gl2NineToEightCP.dual 1) 1 ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ, M * Q0_witness = Q0_witness * M →
      gl2NineToEightCP.dual ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₘ M) *
        (piSym2 Q0_witness ⊗ₘ piSym2 Q0_witness) =
      (piSym2 Q0_witness ⊗ₘ piSym2 Q0_witness) *
        gl2NineToEightCP.dual ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₘ M)) :=
  gl2NineToEight_noncommuting_posDef_witness

/-- **Master Theorem III.3 (Universal Three-Row Schur Bialternant Identity, Weyl Dimension & Linear Independence)**:
For every three-row partition `λ = (λ₁, λ₂, λ₃)`, the SSYT-defined Schur polynomial `schurPoly3 λ`
satisfies `Δ · s_λ = A_{(λ₁+2, λ₂+1, λ₃)}` and `s_λ(1,1,1) = |SSYT3 λ| = (λ₁-λ₂+1)(λ₁-λ₃+2)(λ₂-λ₃+1)/2`,
and distinct three-row Schur polynomials are `ℚ`-linearly independent. -/
theorem master_pillar_III_gl3_universal_bialternant_and_weyl_dimension :
    (∀ lam : Partition3,
      vandermonde3 * schurPoly3 lam = altPoly3 (lam.l1 + 2) (lam.l2 + 1) lam.l3) ∧
    (∀ lam : Partition3,
      MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ)) (schurPoly3 lam) =
        (Fintype.card (SSYT3 lam) : ℚ) ∧
      (Fintype.card (SSYT3 lam) : ℚ) =
        ((lam.l1 - lam.l2 + 1 : ℕ) : ℚ) *
        ((lam.l1 - lam.l3 + 2 : ℕ) : ℚ) *
        ((lam.l2 - lam.l3 + 1 : ℕ) : ℚ) / 2) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Partition3),
      Function.Injective f →
      ∀ c : ι → ℚ, ∑ k : ι, c k • schurPoly3 (f k) = 0 → ∀ k : ι, c k = 0) :=
  ⟨vandermonde3_mul_schurPoly3,
   schurPoly3_weyl_dimension,
   fun f hf c hsum => schurPoly3_linearIndependent f hf c hsum⟩

/-- **Master Theorem III.4 (`GL₃` `(Sym² ℂ³)^{⊗ 3}` 7-Sector Character Decomposition, Uniqueness, Strict Positivity `N₃(λ) ≥ 1`, and `216 = 6³` Conservation)**:
Complete 7-partition character identity `h₂³ = 1 s_{(6,0,0)} + 2 s_{(5,1,0)} + 3 s_{(4,2,0)} + 1 s_{(4,1,1)} + 1 s_{(3,3,0)} + 2 s_{(3,2,1)} + 1 s_{(2,2,2)}`,
uniqueness of the multiplicities `(1, 2, 3, 1, 1, 2, 1)`, strict positivity `∀ λ (|λ| = 6), N₃(λ) ≥ 1`,
irreducible Weyl dimensions `(28, 35, 27, 10, 10, 8, 1)`, and `216 = h₂(1,1,1)³ = 6³`. -/
theorem master_pillar_III_gl3_sym2_cube_multiplicity_positivity_and_dimensions :
    (h2Poly3 ^ 3 =
      (1 : ℚ) • schurPoly3 p600 +
      (2 : ℚ) • schurPoly3 p510 +
      (3 : ℚ) • schurPoly3 p420 +
      (1 : ℚ) • schurPoly3 p411 +
      (1 : ℚ) • schurPoly3 p330 +
      (2 : ℚ) • schurPoly3 p321 +
      (1 : ℚ) • schurPoly3 p222) ∧
    (h2Poly3 ^ 3 = ∑ k : Fin 7, (gl3Sym2CubeMult k : ℚ) • schurPoly3 (gl3SevenPartitions k)) ∧
    (∀ c : Fin 7 → ℚ,
      h2Poly3 ^ 3 = ∑ k : Fin 7, c k • schurPoly3 (gl3SevenPartitions k) →
      ∀ k : Fin 7, c k = (gl3Sym2CubeMult k : ℚ)) ∧
    (∀ k : Fin 7, 1 ≤ gl3Sym2CubeMult k) ∧
    (∀ lam : Partition3, lam.size = 6 →
      ∃! k : Fin 7, gl3SevenPartitions k = lam ∧ 1 ≤ gl3Sym2CubeMult k) ∧
    (∀ k : Fin 7,
      MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ)) (schurPoly3 (gl3SevenPartitions k)) =
        (gl3SevenDimensions k : ℚ) ∧
      Fintype.card (SSYT3 (gl3SevenPartitions k)) = gl3SevenDimensions k) ∧
    (∑ k : Fin 7, gl3Sym2CubeMult k * gl3SevenDimensions k = 216 ∧
      1 * 28 + 2 * 35 + 3 * 27 + 1 * 10 + 1 * 10 + 2 * 8 + 1 * 1 = 216 ∧
      MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ)) h2Poly3 = 6 ∧
      MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ)) (h2Poly3 ^ 3) = 216 ∧
      (6 : ℕ) ^ 3 = 216) :=
  ⟨h2Poly3_cube_schur_decomposition_explicit,
   h2Poly3_cube_schur_decomposition,
   gl3Sym2CubeMult_unique,
   gl3Sym2CubeMult_all_ge_one.1,
   gl3Sym2CubeMult_all_ge_one.2,
   gl3SevenPartitions_dimensions,
   gl3Sym2Cube_dimension_conservation⟩

end SchurWeylBlock.Master

end
