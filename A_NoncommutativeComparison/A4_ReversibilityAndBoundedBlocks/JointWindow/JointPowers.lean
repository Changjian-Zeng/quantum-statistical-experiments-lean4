import PoweredRows

noncomputable section
namespace JointPowers
open Matrix NormedSpace JointOrdered JointTransport
open scoped Kronecker
set_option maxHeartbeats 1200000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
open scoped Matrix.Norms.L2Operator

variable (W : Submodule ℝ (Pair I J)) (C : Pair I J) (q p : ℕ)

def jointLift : W →ₗ[ℝ] Pair (Fin q → I) (Fin p → J) where
  toFun x := (liftSum x.val.1 q, liftSum x.val.2 p)
  map_add' _ _ := Prod.ext (lift_add _ _ _) (lift_add _ _ _)
  map_smul' _ _ := Prod.ext (lift_real _ _ _) (lift_real _ _ _)

def constantLift : Pair (Fin q → I) (Fin p → J) :=
  (liftSum C.1 q, liftSum C.2 p)

theorem joint_self (hs : JointSelf W) : JointSelf (jointLift W q p).range := by
  intro a
  obtain ⟨x, rfl⟩ := (jointLift W q p).surjective_rangeRestrict a
  exact ⟨lift_hermitian (hs x).1 q, lift_hermitian (hs x).2 p⟩

theorem joint_brackets (hb : ClosedBrackets W) : ClosedBrackets (jointLift W q p).range := by
  intro a b
  obtain ⟨x, rfl⟩ := (jointLift W q p).surjective_rangeRestrict a
  obtain ⟨y, rfl⟩ := (jointLift W q p).surjective_rangeRestrict b
  refine ⟨⟨_, hb x y⟩, ?_⟩
  change (liftSum (Complex.I • (x.val.1 * y.val.1 - y.val.1 * x.val.1)) q,
      liftSum (Complex.I • (x.val.2 * y.val.2 - y.val.2 * x.val.2)) p) =
    (Complex.I • (liftSum x.val.1 q * liftSum y.val.1 q - liftSum y.val.1 q * liftSum x.val.1 q),
     Complex.I • (liftSum x.val.2 p * liftSum y.val.2 p - liftSum y.val.2 p * liftSum x.val.2 p))
  simp only [lift_smul, lift_bracket]

theorem joint_central (central : ∀ x : W, Commute C (x : Pair I J))
    (a : (jointLift W q p).range) : Commute (constantLift C q p) a.val := by
  obtain ⟨x, rfl⟩ := (jointLift W q p).surjective_rangeRestrict a
  have l : Commute C.1 x.val.1 := congrArg Prod.fst (central x).eq
  have r : Commute C.2 x.val.2 := congrArg Prod.snd (central x).eq
  exact Prod.ext (lift_commute l q).eq (lift_commute r p).eq

theorem joint_open {U : Set W} (hu : IsOpen U) :
    IsOpen ((jointLift W q p).rangeRestrict '' U) :=
  (jointLift W q p).rangeRestrict.isOpenMap_of_finiteDimensional
    (jointLift W q p).surjective_rangeRestrict U hu

def ScaledLogs (U : Set W) : Prop :=
  ∀ x ∈ U, (q : ℝ) * Real.log (exp (C.1 + x.val.1)).trace.re =
    (p : ℝ) * Real.log (exp (C.2 + x.val.2)).trace.re

theorem image_logs (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W)
    {U : Set W} (hl : ScaledLogs W C q p U)
    (a : (jointLift W q p).range) (ha : a ∈ (jointLift W q p).rangeRestrict '' U) :
    Real.log (exp ((constantLift C q p).1 + a.val.1)).trace.re =
      Real.log (exp ((constantLift C q p).2 + a.val.2)).trace.re := by
  obtain ⟨x, hx, rfl⟩ := ha
  exact (log_lift hc.1 (hs x).1 q).trans ((hl x hx).trans (log_lift hc.2 (hs x).2 p).symm)

variable [Nonempty I] [Nonempty J] {U : Set W}

theorem power_channels (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W)
    (hb : ClosedBrackets W) (central : ∀ x : W, Commute C (x : Pair I J))
    (hu : IsOpen U) (hne : U.Nonempty) (hl : ScaledLogs W C q p U) :
    ∃ (F : Sq (Fin q → I) →ₗ[ℂ] Sq (Fin p → J)) (R : Sq (Fin p → J) →ₗ[ℂ] Sq (Fin q → I)),
      Channel F ∧ Channel R ∧ ∀ H D : W,
      F (copies (JointTransport.row C.1 H.val.1 D.val.1) q) = copies (JointTransport.row C.2 H.val.2 D.val.2) p ∧
      R (copies (JointTransport.row C.2 H.val.2 D.val.2) p) = copies (JointTransport.row C.1 H.val.1 D.val.1) q := by
  let M := jointLift W q p
  let K := constantLift C q p
  have k : K.1.IsHermitian ∧ K.2.IsHermitian :=
    ⟨lift_hermitian hc.1 q, lift_hermitian hc.2 p⟩
  have e := translated_logs M.range K (joint_central W C q p central)
    (image_logs W C q p hc hs hl)
  obtain ⟨F, R, hf, hr, eq⟩ := row_channels M.range K k (joint_self W q p hs)
    (joint_brackets W q p hb) (joint_central W C q p central) (joint_open W q p hu)
    (hne.image M.rangeRestrict) e
  refine ⟨F, R, hf, hr, ?_⟩
  intro H D
  rw [← row_lift, ← row_lift]
  exact eq (M.rangeRestrict H) (M.rangeRestrict D)

theorem block_channels {τ : Type} (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W)
    (hb : ClosedBrackets W) (central : ∀ x : W, Commute C (x : Pair I J))
    (hu : IsOpen U) (hne : U.Nonempty) (hl : ScaledLogs W C q p U)
    (H : W) (D : τ → W) (X : τ → Sq I) (Y : τ → Sq J)
    (hx : ∀ i, X i = JointTransport.row C.1 H.val.1 (D i).val.1)
    (hy : ∀ i, Y i = JointTransport.row C.2 H.val.2 (D i).val.2) :
    ∃ (F : Sq (Fin q → I) →ₗ[ℂ] Sq (Fin p → J)) (R : Sq (Fin p → J) →ₗ[ℂ] Sq (Fin q → I)),
      Channel F ∧ Channel R ∧ ∀ i, F (copies (X i) q) = copies (Y i) p ∧
        R (copies (Y i) p) = copies (X i) q := by
  obtain ⟨F, R, hf, hr, eq⟩ := power_channels W C q p hc hs hb central hu hne hl
  exact ⟨F, R, hf, hr, fun i => by rw [hx, hy]; exact eq H (D i)⟩


omit [Nonempty I] [Nonempty J] in
theorem product_logs (central : ∀ x : W, Commute C (x : Pair I J))
    (hl : ∀ x ∈ U, (q : ℝ) * Real.log (exp C.1 * exp x.val.1).trace.re =
      (p : ℝ) * Real.log (exp C.2 * exp x.val.2).trace.re) : ScaledLogs W C q p U := by
  intro x hx
  have l : Commute C.1 x.val.1 := congrArg Prod.fst (central x).eq
  have r : Commute C.2 x.val.2 := congrArg Prod.snd (central x).eq
  rw [Matrix.exp_add_of_commute _ _ l, Matrix.exp_add_of_commute _ _ r]
  exact hl x hx

theorem rational_blocks {τ : Type} (hq : 0 < q) (hp : 0 < p)
    (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W) (hb : ClosedBrackets W)
    (central : ∀ x : W, Commute C (x : Pair I J)) (hu : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ x ∈ U, Real.log (exp C.1 * exp x.val.1).trace.re =
      (p : ℝ) / q * Real.log (exp C.2 * exp x.val.2).trace.re)
    (H : W) (D : τ → W) (X : τ → Sq I) (Y : τ → Sq J)
    (hx : ∀ i, X i = JointTransport.row C.1 H.val.1 (D i).val.1)
    (hy : ∀ i, Y i = JointTransport.row C.2 H.val.2 (D i).val.2) :
    0 < (p : ℝ) / q ∧
      ∃ (F : Sq (Fin q → I) →ₗ[ℂ] Sq (Fin p → J)) (R : Sq (Fin p → J) →ₗ[ℂ] Sq (Fin q → I)),
        Channel F ∧ Channel R ∧ ∀ i, F (copies (X i) q) = copies (Y i) p ∧
          R (copies (Y i) p) = copies (X i) q := by
  have a : 0 < (q : ℝ) := by exact_mod_cast hq
  have b : 0 < (p : ℝ) := by exact_mod_cast hp
  refine ⟨div_pos b a, block_channels W C q p hc hs hb central hu hne
    (product_logs W C q p central ?_) H D X Y hx hy⟩
  intro x hx'
  rw [hl x hx', ← mul_assoc, mul_div_cancel₀ _ a.ne']

end JointPowers