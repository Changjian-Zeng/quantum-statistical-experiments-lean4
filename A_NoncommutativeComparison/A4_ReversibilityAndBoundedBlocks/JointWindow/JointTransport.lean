import KrausForm

noncomputable section
namespace JointTransport
open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
open JointOrdered
open scoped Matrix.Norms.L2Operator

variable {E : Type} [Ring E] [StarRing E] [Algebra ℂ E]
    (f : E →⋆ₐ[ℂ] Sq I) (g : E →⋆ₐ[ℂ] Sq J)
    [FiniteDimensional ℂ E]

theorem representation_channel (C : Sq I) (D : Sq J) (hd : D.IsHermitian)
    (faith : ∀ a, g a = 0 → a = 0)
    (comm : ∀ a, Commute D (g a))
    (matchTrace : ∀ a, (exp C * f a).trace = (exp D * g a).trace) :
    ∃ F : Sq I →ₗ[ℂ] Sq J, Channel F ∧ ∀ a, F (exp C * f a) = exp D * g a := by
  obtain ⟨S, pair, adj, recover⟩ := transfer f g D C hd faith comm matchTrace
  let T := g.toAlgHom.toLinearMap.comp S
  have hT (H) : T H = g (S H) := rfl
  have e (H) : T Hᴴ = (T H)ᴴ := by rw [hT, hT, adj, map_star, star_eq_conjTranspose]
  let Q := exp ((1 / 2 : ℝ) • D)
  have hq : Q.IsHermitian :=
    (hd.smul (show IsSelfAdjoint (1 / 2 : ℝ) from star_trivial _)).exp
  have sq : Q * Q = exp D := by
    have z : Qᴴ * Q = exp D := half_factor hd
    rwa [hq.eq] at z
  have central (a) : Commute Q (g a) := by
    apply Commute.exp_left
    show ((1 / 2 : ℝ) • D) * g a = g a * ((1 / 2 : ℝ) • D)
    rw [Matrix.smul_mul, Matrix.mul_smul, (comm a).eq]
  let F : Sq I →ₗ[ℂ] Sq J := {
    toFun := fun H => exp D * T H
    map_add' := by intros; rw [map_add, Matrix.mul_add]
    map_smul' := by intros; rw [map_smul, Matrix.mul_smul]; rfl }
  have sandwich (H) : Q * T H * Q = exp D * g (S H) := by
    rw [hT, Matrix.mul_assoc, ← (central _).eq, ← Matrix.mul_assoc, sq]
  have test (H b) : (g b * (Q * T H * Q)).trace = (f b * H).trace := by
    rw [sandwich, pair]
  have p := choi_pos f g Q T hq (Matrix.isUnit_exp _) central test (fun H => ⟨S H, rfl⟩) e
  have pf := choi_conjugate T F Q (fun H => by rw [hq.eq, sandwich]; rfl) p
  have tp (H : Sq I) : (F H).trace = H.trace := by
    have z := pair H 1
    rw [map_one, map_one, Matrix.one_mul, Matrix.one_mul] at z
    exact z
  refine ⟨F, channel_of_choi F tp pf, ?_⟩
  intro a
  change exp D * g (S (exp C * f a)) = _
  rw [recover]

variable (W : Submodule ℝ (Pair I J)) (C : Pair I J)

theorem generated_central (hc : C.1.IsHermitian ∧ C.2.IsHermitian)
    (central : ∀ x : W, Commute C (x : Pair I J))
    (a : Pair I J) (ha : a ∈ StarAlgebra.adjoin ℂ (W : Set (Pair I J))) : Commute C a := by
  have h : star C = C := Prod.ext hc.1.eq hc.2.eq
  induction ha using StarAlgebra.adjoin_induction with
  | mem x hx => exact central ⟨x, hx⟩
  | algebraMap c => exact Algebra.commute_algebraMap_right c C
  | add x y _ _ hx hy => exact hx.add_right hy
  | mul x y _ _ hx hy => exact hx.mul_right hy
  | star x _ hx =>
    have e := congrArg star hx.eq
    rw [star_mul, star_mul, h] at e
    exact e.symm

theorem exp_generated (x : W) :
    exp (x : Pair I J) ∈ StarAlgebra.adjoin ℂ (W : Set (Pair I J)) := by
  let G := StarAlgebra.adjoin ℂ (W : Set (Pair I J))
  have closed : IsClosed (G : Set (Pair I J)) :=
    G.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  exact NormedSpace.exp_mem (R := ℂ) closed (StarAlgebra.mem_adjoin_of_mem ℂ x.property)

variable [Nonempty I] [Nonempty J] {U : Set W}

theorem common_channels (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W)
    (br : ClosedBrackets W) (central : ∀ x : W, Commute C (x : Pair I J))
    (hu : IsOpen U) (hne : U.Nonempty) (hl : CommonLogs W C U) :
    ∃ (F : Sq I →ₗ[ℂ] Sq J) (R : Sq J →ₗ[ℂ] Sq I), Channel F ∧ Channel R ∧
      ∀ a ∈ StarAlgebra.adjoin ℂ (W : Set (Pair I J)),
        F (exp C.1 * a.1) = exp C.2 * a.2 ∧ R (exp C.2 * a.2) = exp C.1 * a.1 := by
  let G := StarAlgebra.adjoin ℂ (W : Set (Pair I J))
  have : FiniteDimensional ℂ G :=
    inferInstanceAs (FiniteDimensional ℂ G.toSubalgebra.toSubmodule)
  let l := (StarAlgHom.fst ℂ (Sq I) (Sq J)).comp G.subtype
  let r := (StarAlgHom.snd ℂ (Sq I) (Sq J)).comp G.subtype
  have supp (a : G) : l a = 0 ↔ r a = 0 := joint_support W C hc hs br hu hne hl _ a.property
  have left (a : G) (ha : l a = 0) : a = 0 := Subtype.ext (Prod.ext ha ((supp a).mp ha))
  have right (a : G) (ha : r a = 0) : a = 0 := Subtype.ext (Prod.ext ((supp a).mpr ha) ha)
  have cl (a : G) : Commute C.1 (l a) :=
    congrArg Prod.fst (generated_central W C hc central _ a.property).eq
  have cr (a : G) : Commute C.2 (r a) :=
    congrArg Prod.snd (generated_central W C hc central _ a.property).eq
  have eq (a : G) : (exp C.1 * l a).trace = (exp C.2 * r a).trace :=
    joint_trace W C hc hs br hu hne hl _ a.property
  obtain ⟨F, hf, ef⟩ := representation_channel l r C.1 C.2 hc.2 right cr eq
  obtain ⟨R, hr, er⟩ := representation_channel r l C.2 C.1 hc.1 left cl (fun a => (eq a).symm)
  exact ⟨F, R, hf, hr, fun a ha => ⟨ef ⟨a, ha⟩, er ⟨a, ha⟩⟩⟩


def row (D H A : Sq I) : Sq I :=
  exp D * exp ((1 / 2 : ℝ) • H) * exp A * exp ((1 / 2 : ℝ) • H)

theorem row_channels (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W)
    (br : ClosedBrackets W) (central : ∀ x : W, Commute C (x : Pair I J))
    (hu : IsOpen U) (hne : U.Nonempty) (hl : CommonLogs W C U) :
    ∃ (F : Sq I →ₗ[ℂ] Sq J) (R : Sq J →ₗ[ℂ] Sq I), Channel F ∧ Channel R ∧
      ∀ H D : W, F (row C.1 H.val.1 D.val.1) = row C.2 H.val.2 D.val.2 ∧
        R (row C.2 H.val.2 D.val.2) = row C.1 H.val.1 D.val.1 := by
  obtain ⟨F, R, hf, hr, eq⟩ := common_channels W C hc hs br central hu hne hl
  refine ⟨F, R, hf, hr, ?_⟩
  intro H D
  have hh := exp_generated W ((1 / 2 : ℝ) • H)
  have ed := eq _ (mul_mem (mul_mem hh (exp_generated W D)) hh)
  simpa only [row, pair_exp, Prod.fst_mul, Prod.snd_mul, Submodule.coe_smul_of_tower,
    Prod.smul_fst, Prod.smul_snd, Matrix.mul_assoc] using ed

theorem family_channels {τ : Type} (hc : C.1.IsHermitian ∧ C.2.IsHermitian) (hs : JointSelf W)
    (br : ClosedBrackets W) (central : ∀ x : W, Commute C (x : Pair I J))
    (hu : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ x ∈ U, Real.log (exp (C.1 + x.val.1)).trace.re =
      Real.log (exp (C.2 + x.val.2)).trace.re) (H : W) (D : τ → W)
    (X : τ → Sq I) (Y : τ → Sq J)
    (hx : ∀ i, X i = row C.1 H.val.1 (D i).val.1)
    (hy : ∀ i, Y i = row C.2 H.val.2 (D i).val.2) :
    ∃ (F : Sq I →ₗ[ℂ] Sq J) (R : Sq J →ₗ[ℂ] Sq I), Channel F ∧ Channel R ∧
      ∀ i, F (X i) = Y i ∧ R (Y i) = X i := by
  obtain ⟨F, R, hf, hr, eq⟩ := row_channels W C hc hs br central hu hne
    (translated_logs W C central hl)
  exact ⟨F, R, hf, hr, fun i => by rw [hx, hy]; exact eq H (D i)⟩

end JointTransport