import LieMemoryTurns

noncomputable section
namespace LieMemory
open Matrix Module Filter Topology NormedSpace

variable {d : ℕ} {H : Space d} {S : Set (Space d)}

open scoped Matrix.Norms.Frobenius in
theorem turn_unitary (hh : H.IsHermitian) (t : ℝ) : turn H t ∈ unitary (Space d) := by
  unfold turn
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  change (t • (Complex.I • ((1/2:ℝ) • H)))ᴴ = _
  rw [conjTranspose_smul,conjTranspose_smul,conjTranspose_smul,hh.eq,
    star_trivial t,star_trivial (1/2:ℝ),Complex.star_def,Complex.conj_I,neg_smul,smul_neg]

open scoped Matrix.Norms.L2Operator

theorem recurrent_turns [NeZero d] (hh : H.IsHermitian) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (turn H ∘ t) atTop (𝓝 1) := by
  let u : ℕ → Space d := fun n => turn H n
  have h (n) : u n ∈ Metric.closedBall (0 : Space d) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (CStarRing.norm_of_mem_unitary (turn_unitary hh n)).le
  obtain ⟨Y,_,φ,hφ,hl⟩ := (isCompact_closedBall (0 : Space d) 1).tendsto_subseq h
  have hu (n) : star (u n) * u n = 1 := (Unitary.mem_iff.mp (turn_unitary hh n)).1
  have hy : star Y * Y = 1 := tendsto_nhds_unique (hl.star.mul hl)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hu (φ n)).symm))
  let t := fun n => (φ (n+n) : ℝ) - (φ n : ℝ)
  have ht : Tendsto t atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    unfold t
    exact le_sub_iff_add_le.mpr (by exact_mod_cast hφ.add_le_nat n n)
  have hk : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have hp := hl.star.mul (hl.comp hk)
  rw [hy] at hp
  refine ⟨t,ht,hp.congr' (Eventually.of_forall fun n => ?_)⟩
  change star (u (φ n)) * turn H (φ (n+n)) = turn H (t n)
  have he : (φ (n+n) : ℝ) = (φ n : ℝ) + t n := by unfold t; ring
  rw [he,turn_add,← Matrix.mul_assoc]
  change star (u (φ n)) * u (φ n) * _ = _
  rw [hu,Matrix.one_mul]

theorem rotated_end [NeZero d] {F : Type} {V : F → Submodule ℝ (Space d)}
    {U : F → Space d} {B : F → ℝ → Space d} (hh : H.IsHermitian)
    (hb : ∀ f, maximalFamily V f → Tendsto (B f) atTop (𝓝 (U f)))
    (h : ∀ f, maximalFamily V f → ∀ X ∈ S, ∀ᶠ t in atTop,
      (B f t)ᴴ * ((turn H t)ᴴ * X * turn H t) * B f t ∈ V f) :
    EndLimit (swept H S) V U := by
  obtain ⟨t,ht,hu⟩ := recurrent_turns hh
  rintro f hf _ ⟨X,hx,v,rfl⟩
  let s := fun n => t n + v
  have hs : Tendsto s atTop atTop := tendsto_atTop_add_const_right _ _ ht
  have hh' : Tendsto (turn H ∘ s) atTop (𝓝 (turn H v)) := by
    have hk := hu.mul (tendsto_const_nhds (x := turn H v))
    rw [Matrix.one_mul] at hk
    exact hk.congr' (Eventually.of_forall fun n => (turn_add H (t n) v).symm)
  exact ⟨B f ∘ s,fun n => (turn H (s n))ᴴ * X * turn H (s n),
    (hb f hf).comp hs,(hh'.star.mul tendsto_const_nhds).mul hh',hs.eventually (h f hf X hx)⟩

theorem recurrent_generation [NeZero d] {F : Type} {V : F → Submodule ℝ (Space d)}
    {U : F → Space d} {T : Set (Space d)} {B : F → ℝ → Space d} {h : ℕ}
    (X : Fin h → Space d) (a : Fin h)
    (hb : ∀ f, maximalFamily V f → Tendsto (B f) atTop (𝓝 (U f)))
    (hm : ∀ f, maximalFamily V f → ∀ j, ∀ᶠ t in atTop,
      let A := turn (anchor (X a)) t
      (B f t)ᴴ * (Aᴴ * direction (X a) (X j) * A) * B f t ∈ V f)
    (added : AddedLimit T V U) (hs : rowTurns X a ⊆ closure (jumpDirections T))
    {f : F} (hf : maximalFamily V f) (hu : (U f)ᴴ * U f = 1)
    (hn : ∀ Y ∈ directions X a, U f * Y * (U f)ᴴ ∈ directions X a)
    (hv : V f ≤ directions X a) : V f = directions X a := by
  have hh : (anchor (X a)).IsHermitian := cfc_predicate Real.log _
  refine row_generation X a (rotated_end hh hb ?_) added hs hf hu hn hv
  rintro g hg _ ⟨j,rfl⟩
  exact hm g hg j

end LieMemory
