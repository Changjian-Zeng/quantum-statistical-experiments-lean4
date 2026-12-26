import QuantumFlags.PureFlags

noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
variable {I O J R : Type*} [Fintype I] [DecidableEq I] [Fintype O]
  [Fintype J] [DecidableEq J] [Fintype R]
variable {H : Type*} [Fintype H] [DecidableEq H] [DecidableEq O]

/-- Independent return forces the support conditions on every branch. -/
theorem physical_row (a : J → ℝ) (x : J → H → ℂ)
    (X : Matrix I I ℂ) (U : Matrix O O ℂ)
    (ha : ∀ j, 0 ≤ a j)
    (ho : ∀ j k, 0 < a j → 0 < a k → rayInner (x j) (x k) = if j = k then 1 else 0)
    (hx : X.PosDef) (tx : X.trace = 1) (tu : U.trace = 1)
    (K : R → Matrix (H × O) (I × H) ℂ) (tp : ∑ r, (K r)ᴴ * K r = 1)
    (ret : (∑ r, K r * (X ⊗ₖ rayState a x) * (K r)ᴴ) = rayState a x ⊗ₖ U) :
    FlagRow a X U (flagBlocks K (occupied a x)) ∧
      ∀ j, 0 < a j → ∀ r, (∑ k, outputFrame O (occupied a x) k *
        (outputFrame O (occupied a x) k)ᴴ) * branchMap K (occupied a x) j r =
          branchMap K (occupied a x) j r := by
  classical
  rw [← occupied_state a x ha] at ret
  have out := expand_return a (occupied a x) X U K ret
  let B := outputFrame O (occupied a x)
  let T := branchMap K (occupied a x)
  have orth : ∀ j k, 0 < a k → (B j)ᴴ * B k = if j = k then 1 else 0 :=
    occupied_orth a x ho
  have fix := support_range a X U B T ha hx orth out
  refine ⟨⟨ha, hx.posSemidef, tx, tu, ?_, frame_output a X U B T ha orth out⟩, fix⟩
  intro j hj
  refine (frame_tp B (T j) (fix j hj)).trans ?_
  change ∑ r, (branchMap K (occupied a x) j r)ᴴ * branchMap K (occupied a x) j r = _
  rw [branch_gram K tp]
  simp [occupied, hj, ho j j hj hj]

omit [DecidableEq H] in
theorem occupied_cross (a b : J → ℝ) (x y : J → H → ℂ) (hf : PureFlags a b x y) :
    (∀ j, rayInner (occupied a x j) (occupied b y j) ≠ 0 → 0 < a j ∧ 0 < b j) ∧
    (∃ j, rayInner (occupied a x j) (occupied b y j) ≠ 0) ∧
    (∀ j k, j ≠ k → rayInner (occupied a x j) (occupied b y k) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases ha : 0 < a j <;> by_cases hb : 0 < b j <;> simp [occupied, ha, hb, rayInner]
  · obtain ⟨j, ha, hb, hn⟩ := hf.common
    exact ⟨j, by simpa [occupied, ha, hb] using hn⟩
  · intro j k e
    by_cases ha : 0 < a j
    · by_cases hb : 0 < b k
      · simpa [occupied, ha, hb] using hf.mixed j k ha hb e
      · simp [occupied, hb, rayInner]
    · simp [occupied, ha, rayInner]

/-- The target need not be faithful. No support assumption on any Kraus
branch is an input to the theorem. -/
theorem physical_replacement (a b : J → ℝ) (x y : J → H → ℂ) (hf : PureFlags a b x y)
    (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (hx : X.PosDef) (hy : Y.PosDef) (tx : X.trace = 1) (ty : Y.trace = 1)
    (tu : U.trace = 1) (tv : V.trace = 1)
    (K : R → Matrix (H × O) (I × H) ℂ) (tp : ∑ r, (K r)ᴴ * K r = 1)
    (l : (∑ r, K r * (X ⊗ₖ rayState a x) * (K r)ᴴ) = rayState a x ⊗ₖ U)
    (s : (∑ r, K r * (Y ⊗ₖ rayState b y) * (K r)ᴴ) = rayState b y ⊗ₖ V) :
    ClassicalReplacement J R X Y U V := by
  obtain ⟨hL,fL⟩ := physical_row a x X U hf.nonnegL hf.left hx tx tu K tp l
  obtain ⟨hR,fR⟩ := physical_row b y Y V hf.nonnegR hf.right hy ty tv K tp s
  obtain ⟨shared,witness,off⟩ := occupied_cross a b x y hf
  let p := occupied a x
  let q := occupied b y
  let d := fun j => rayInner (p j) (q j)
  refine replace_support a b d X Y U V _ _ hL hR ⟨shared,witness,?_⟩
  intro j nz
  obtain ⟨hj,hk⟩ := shared j nz
  refine (frame_cross (outputFrame O p) (outputFrame O q)
    (branchMap K p j) (branchMap K q j) d ?_ (fL j hj) (fR j hk)).trans
      (branch_gram K tp p q j)
  intro k m
  by_cases e : k = m
  · subst m
    simp [outputFrame, rayOut_inner, d]
  · simp [outputFrame, rayOut_inner, p, q, off k m e, e]

end QuantumFlags
