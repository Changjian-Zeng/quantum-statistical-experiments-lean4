import Centralizer
noncomputable section
namespace LieMemory
open Matrix Module
variable {d : ℕ} {V : Submodule ℝ (Space d)} {X Y Z : Space d}

def complexForm (V : Submodule ℝ (Space d)) : Submodule ℂ (Space d) :=
  Submodule.span ℂ (V : Set (Space d))

theorem real_part_mem (hx : X ∈ V) : X ∈ complexForm V := Submodule.subset_span hx

def assembleParts (V : Submodule ℝ (Space d)) : (V × V) →ₗ[ℝ] complexForm V where
  toFun xy := ⟨(xy.1 : Space d) + Complex.I • (xy.2 : Space d),
    (complexForm V).add_mem (real_part_mem xy.1.property)
      ((complexForm V).smul_mem _ (real_part_mem xy.2.property))⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,smul_add]
    abel
  map_smul' := by
    intro r x
    apply Subtype.ext
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,
      RingHom.id_apply,smul_add,smul_comm Complex.I r]

theorem split_parts {M : Space d} (hm : M ∈ complexForm V) :
    ∃ X ∈ V, ∃ Y ∈ V, M = X + Complex.I • Y := by
  induction hm using Submodule.span_induction with
  | mem x hx => exact ⟨x,hx,0,V.zero_mem,by simp⟩
  | zero => exact ⟨0,V.zero_mem,0,V.zero_mem,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨c,hc,e,he,rfl⟩ := hy
    exact ⟨a+c,V.add_mem ha hc,b+e,V.add_mem hb he,by rw [smul_add]; abel⟩
  | smul z x _ hx =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    refine ⟨z.re • a - z.im • b,V.sub_mem (V.smul_mem _ ha) (V.smul_mem _ hb),
      z.im • a + z.re • b,V.add_mem (V.smul_mem _ ha) (V.smul_mem _ hb),?_⟩
    conv_lhs => rw [← Complex.re_add_im z]
    simp only [add_smul,smul_add,mul_smul,Complex.coe_smul,smul_comm Complex.I z.im,
      smul_comm Complex.I z.re]
    rw [← mul_smul, Complex.I_mul_I,neg_one_smul,smul_neg]
    abel

theorem assemble_bijective (hh : V ≤ hermitianPart d) : Function.Bijective (assembleParts V) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ e
    have a : (x : Space d) + Complex.I • (y : Space d) = 0 := congrArg Subtype.val e
    have b := congrArg Matrix.conjTranspose a
    rw [conjTranspose_add,conjTranspose_smul,(show (x : Space d).IsHermitian from hh x.property).eq,
      (show (y : Space d).IsHermitian from hh y.property).eq,Complex.star_def,
      Complex.conj_I,neg_smul,conjTranspose_zero,← sub_eq_add_neg,sub_eq_zero] at b
    have xx : (2 : ℂ) • (x : Space d) = 0 := by rw [two_smul]; rwa [← b] at a
    have x0 := (smul_eq_zero.mp xx).resolve_left (by norm_num)
    have y0 := (smul_eq_zero.mp (b.symm.trans x0)).resolve_left Complex.I_ne_zero
    exact Prod.ext (Subtype.ext x0) (Subtype.ext y0)
  · intro x
    obtain ⟨a,ha,b,hb,e⟩ := split_parts x.property
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext e.symm⟩

theorem complex_dimension (hh : V ≤ hermitianPart d) :
    finrank ℂ (complexForm V) = finrank ℝ V := by
  have e := (LinearEquiv.ofBijective _ (assemble_bijective hh)).finrank_eq
  rw [finrank_prod,← finrank_mul_finrank ℝ ℂ (complexForm V),Complex.finrank_real_complex] at e
  omega

def commutator (Z : Space d) : End ℂ (Space d) where
  toFun x := Z*x - x*Z
  map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul,add_sub_add_comm]
  map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul,smul_sub,RingHom.id_apply]

theorem commutator_mem (cl : ClosedUnderAction V) (hz : Z ∈ V) (hx : X ∈ V) :
    commutator Z X ∈ complexForm V := by
  have h : Complex.I • commutator Z X ∈ complexForm V := real_part_mem (cl Z hz X hx)
  simpa only [inv_smul_smul₀ Complex.I_ne_zero] using
    (complexForm V).smul_mem Complex.I⁻¹ h

theorem bracket_closed (cl : ClosedUnderAction V) (hx : X ∈ complexForm V)
    (hy : Y ∈ complexForm V) : commutator X Y ∈ complexForm V := by
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul z x _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a
  | mem y h =>
    have eq : commutator X y = -commutator y X := (neg_sub _ _).symm
    rw [eq]
    apply Submodule.neg_mem
    clear eq
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
    | smul z x _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a
    | mem x hx => exact commutator_mem cl h hx

def restrictedAd (cl : ClosedUnderAction V) (hz : Z ∈ V) : End ℂ (complexForm V) :=
  (commutator Z).restrict (fun _ hx => bracket_closed cl (real_part_mem hz) hx)

theorem complex_image (V : Submodule ℝ (Space d)) (Z : Space d) :
    (complexForm V).map (commutator Z) = complexForm (orbit V Z) := by
  unfold complexForm
  rw [Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    have h : Complex.I • commutator Z x ∈ complexForm (orbit V Z) :=
      real_part_mem (show action Z x ∈ orbit V Z from ⟨x,hx,rfl⟩)
    change commutator Z x ∈ complexForm (orbit V Z)
    simpa only [inv_smul_smul₀ Complex.I_ne_zero] using
      (complexForm (orbit V Z)).smul_mem Complex.I⁻¹ h
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.smul_mem _ Complex.I
      (Submodule.subset_span (show commutator Z x ∈ commutator Z '' (V : Set (Space d)) from ⟨x,hx,rfl⟩))

theorem complex_rank (hh : V ≤ hermitianPart d) (cl : ClosedUnderAction V) (hz : Z ∈ V) :
    finrank ℂ (LinearMap.range (restrictedAd cl hz)) = degree V Z := by
  have sub : orbit V Z ≤ V := by
    rintro _ ⟨x,hx,rfl⟩
    exact cl Z hz x hx
  have eq : (LinearMap.range (restrictedAd cl hz)).map (complexForm V).subtype =
      (complexForm V).map (commutator Z) := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,⟨⟨y,hy⟩,rfl⟩,rfl⟩
  rw [← Submodule.finrank_map_subtype_eq,eq,complex_image]
  exact complex_dimension (sub.trans hh)

end LieMemory
