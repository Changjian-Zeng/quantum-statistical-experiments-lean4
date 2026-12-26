import SpinTransmissionBound

noncomputable section
namespace SpinGrouped
open Module Matrix ContinuousLinearMap BlockDiagMemory QuantumCommon PairedTransfer
open GroupSampling GramPreparation
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {I J G H D : Type} [Fintype I] [Fintype J] [Fintype G] [Fintype H] [Fintype D]

def pad (G : Type) (A : D → I → E) (d : D) : I ⊕ G → E := Sum.elim (A d) (fun _ => 0)
def padded (G H : Type) (P : I → J → ℂ) : I ⊕ G → J ⊕ H → ℂ :=
  Sum.elim (fun i => Sum.elim (P i) (fun _ => 0)) (fun _ _ => 0)

theorem pad_side {r : ℝ} (hr : 0 ≤ r) (G : Type) [Fintype G] {A : D → I → E}
    (ha : SideBound A r) : SideBound (pad G A) r := by
  intro x
  simp only [Fintype.sum_sum_type,pad,Sum.elim_inl,Sum.elim_inr,smul_zero,
    Finset.sum_const_zero,add_zero]
  exact (ha (fun i => x (.inl i))).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hr)

variable [FiniteDimensional ℂ E]

theorem pad_response {r : ℝ} {k : ℕ} {w : I ⊕ G → ℝ} {s : J ⊕ H → ℝ} {P : I → J → ℂ}
    {U V : E →L[ℂ] E} (hr : 0 ≤ r)
    (h : Realizes (fun i => w (.inl i)) (fun j => s (.inl j)) P k r U V) :
    Realizes w s (padded G H P) k r U V := by
  obtain ⟨D,inst,A,B,ha,hb,cr,rk,le,ri⟩ := h
  refine ⟨D,inst,pad G A,pad H B,pad_side hr G ha,pad_side hr H hb,?_,?_,?_,?_⟩
  · rintro (i|i) (j|j) <;> simp [pad,padded,cr]
  · intro d
    refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans (rk d)
    rintro y (⟨i,rfl⟩|⟨j,rfl⟩)
    · cases i with
      | inl i => exact Submodule.subset_span (Or.inl ⟨i,rfl⟩)
      | inr _ => exact Submodule.zero_mem _
    · cases j with
      | inl j => exact Submodule.subset_span (Or.inr ⟨j,rfl⟩)
      | inr _ => exact Submodule.zero_mem _
  · simpa [columnOutput,Fintype.sum_sum_type,pad] using le
  · simpa [columnOutput,Fintype.sum_sum_type,pad] using ri

theorem zero_response {r : ℝ} {k : ℕ} {w : I → ℝ} {s : J → ℝ}
    {U V : E →L[ℂ] E} (hr : 0 ≤ r) (hu : 0 ≤ U) (hv : 0 ≤ V) :
    Realizes w s (fun _ _ => 0) k r U V := by
  refine ⟨Fin 0,inferInstance,fun _ _ => 0, fun _ _ => 0,?_,?_,?_,fun d => Fin.elim0 d,?_,?_⟩
  · intro x
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    exact mul_nonneg hr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro y
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    exact mul_nonneg hr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · simp
  · simpa [columnOutput] using hu
  · simpa [columnOutput] using hv

open Finset SegmentProjection

variable {n m t : ℕ} {p z : ℝ} {A : Spin n}

def spanSet (m t : ℕ) := Ico (-(t:ℤ)) ((m:ℤ)+t)

def Matches (p z : ℝ) (t : ℕ) (w : Fin m → ℝ) (f : ℤ → spinSpace n) : Prop :=
  Set.InjOn f (spanSet m t) ∧ ∃ α ≥ 0, (min m (2*t-1) : ℕ) * α ≤ z ∧
    ∀ (i : Fin m) (x : ℤ), |x - (i.val:ℤ)| < (t:ℤ) → w i ≤ α * weight p (f x)

theorem Matches.bounds {w : Fin m → ℝ} {f : ℤ → spinSpace n}
    (h : Matches p z t w f) (hp : 0 < p) (hq : p < 1/2) (ha : Aᴴ * A = 1) :
    Standard m t (vector A ∘ f) ∧ BandBound t (vector A ∘ f) w (allocation p z A) := by
  obtain ⟨inj,α,hα,fit,le⟩ := h
  constructor
  · intro x y lx ux ly uy
    have iff := inj.eq_iff (show x ∈ (spanSet m t : Set ℤ) from mem_Ico.mpr ⟨lx,ux⟩)
      (show y ∈ (spanSet m t : Set ℤ) from mem_Ico.mpr ⟨ly,uy⟩)
    simp only [Function.comp_apply,vector_inner,ha,Matrix.one_apply,iff]
  refine ⟨spanSet m t,weight p ∘ f,α,BandMass.covers_interval m t,hα,
    fun x _ => (weight_pos hp hq (f x)).le,le,?_⟩
  let e : ↥(spanSet m t) ↪ spinSpace n := ⟨fun x => f x,fun x y he =>
    Subtype.ext (inj x.property y.property he)⟩
  have eq : BandMass.target (spanSet m t) (vector A ∘ f) (weight p ∘ f) =
      mixture (vector A ∘ e) (weight p ∘ e) := by
    unfold BandMass.target mixture
    rw [← Finset.sum_attach]
    rfl
  rw [eq,allocation]
  exact (smul_le_smul_of_nonneg_left (retained_le hp hq e A)
    (Complex.zero_le_real.mpr (mul_nonneg (Nat.cast_nonneg _) hα))).trans
    (smul_le_smul_of_nonneg_right (Complex.real_le_real.mpr fit)
      (coordinates_state (density_state hp hq ha)).1)

end SpinGrouped
