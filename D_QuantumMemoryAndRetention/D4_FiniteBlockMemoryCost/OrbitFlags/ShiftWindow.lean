import ShiftEdges
import ShiftIdentity
import RotatedLimit
import RotatedWeight
import EndProduct
import JumpClosure

noncomputable section
namespace LieMemory
open Matrix Filter Topology Complex
open scoped Matrix.Norms.L2Operator
variable {d h : ℕ} {X : Fin h → Space d} {a : Fin h}

theorem rotated_ratio (S R : LineData d) {U : Space d}
    (hu : U ∈ unitaryGroup (Fin d) ℂ) (he : ∀ x, R.P x = Uᴴ * S.P x * U) :
    U * endRatio R = endRatio S * U := by
  have h₁ : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  rw [endRatio,endRatio,rotated_continued S R hu he,rotated_continued S R hu he,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [← Matrix.mul_assoc,h₁,Matrix.one_mul]
  rw [Matrix.mul_assoc _ U Uᴴ,h₁,Matrix.mul_one]

theorem pulse_extension (X : Fin h → Space d) (a : Fin h) :
    siteExtension X a (fun P : PulseData X a => P.K)
      (openTrace ∘ PulseData.line) (fun P => continued P.line I) (pulseRatios X a) := by
  rintro P _ _ ⟨Q,rfl⟩
  obtain ⟨c,hc,hd,ht,hv⟩ := window_turn P Q
  let U := continued P.line I
  have hu : U ∈ unitaryGroup (Fin d) ℂ := (end_unitary P.compact (pulse_line_off P)).1
  let V := fun n => movingBase P (c n)
  have co (n) : ContinuousOn (V n) Q.K := movingBase_continuous P Q (hd n)
  have un (n u) (ho : u ∈ Q.K) : V n u ∈ unitaryGroup (Fin d) ℂ :=
    movingBase_unitary P Q (hd n) u ho
  let R := rotateLine Q.line Q.K (fun _ => U) Q.compact continuousOn_const (fun _ _ => hu)
  let T := fun n => rotateLine Q.line Q.K (V n) Q.compact (co n) (un n)
  have hR (x) (hx : x ∉ Q.K) : R.P x = 1 :=
    rotateLine_off _ _ _ _ _ _ hx
  have hT (n x) (hx : x ∉ Q.K) : (T n).P x = 1 :=
    rotateLine_off _ _ _ _ _ _ hx
  have hr (x) : R.P x = Uᴴ * Q.line.P x * U := by
    by_cases hx : x ∈ Q.K
    · exact rotateLine_on _ _ _ _ _ _ hx
    rw [hR x hx,pulse_line_off Q x hx,Matrix.mul_one]
    exact (mem_unitaryGroup_iff'.mp hu).symm
  have hy : Tendsto (fun n => (T n).lpWeight) atTop (𝓝 R.lpWeight) :=
    rotateLine_tendsto Q.line Q.K V U Q.compact co un hu hv
  let g := fun n => appendShift P Q (c n)
  have off (n x) (hx : x ∉ (g n).K) : x ∉ P.K ∧ x - c n ∉ Q.K := by
    change x ∉ (appendShift P Q (c n)).K at hx
    rw [appendShift_K P Q (hd n)] at hx
    exact ⟨fun h => hx (Or.inl h),fun h => hx (Or.inr ⟨x-c n,h,by dsimp; ring⟩)⟩
  have edges (n) := shift_edges (g n).compact P.compact Q.compact (pulse_line_off (g n))
    (pulse_line_off P) (hT n) (off n) (shift_identity P Q (hd n) (ht n) (T n)
      (fun _ hx => rotateLine_on _ _ _ _ _ _ hx) (hT n))
  refine ⟨g,?_,?_⟩
  · have top := (normalized_top Q.compact hT hR hy hc).const_mul U
    rw [rotated_ratio Q.line R hu hr] at top
    exact top.congr' (Eventually.of_forall (fun n => (edges n).2.symm))
  · intro x hx
    have ev : ∀ᶠ n in atTop, x ∉ (g n).K := by
      filter_upwards [hc.eventually (shift_off Q x)] with n hn
      change x ∉ (appendShift P Q (c n)).K
      rw [appendShift_K P Q (hd n)]
      exact fun h => h.elim hx hn
    have old := (normalized_old Q.compact hT hR hy hc x).const_mul (openTrace P.line x)
    rw [Matrix.mul_one] at old
    exact ⟨ev, old.congr' (ev.mono fun n h => ((edges n).1 x h).symm)⟩

end LieMemory
