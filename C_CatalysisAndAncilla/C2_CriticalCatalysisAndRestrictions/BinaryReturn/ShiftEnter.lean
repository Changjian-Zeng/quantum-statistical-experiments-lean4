import ShiftNear
import ShiftInput

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}


variable {p q α δ c : ℝ} {T : Matrix O O ℂ}

theorem Model.cap (a : Model X Y E U V T p q α r δ) :
    (r+r+r+r+r+r) • (1 : Matrix I I ℂ) ≤ 1 - α • (1 : Matrix I I ℂ) := by
  rw [le_sub_iff_add_le,← add_smul]
  have k : r+r+r+r+r+r+α ≤ 1 := by linarith only [a.free,a.reserve]
  simpa only [one_smul] using smul_le_smul_of_nonneg_right k
    (zero_le_one : (0:Matrix I I ℂ) ≤ 1)

theorem Model.interior (a : Model X Y E U V T p q α r δ)
    (hy : Y.PosSemidef) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (g : WeakAt X Y U V V s) (hc : 0 < c) (b : between p q (1+r) 1 (exp c))
    (i : t ≠ 0) (j : t ≠ 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ r ∧ Nonempty (Seed X Y U V s t p q α r δ c γ) := by
  obtain ⟨P,k⟩ := frame_exists hu hv tu tv
  obtain ⟨γ,hγ,l,v⟩ := offset_exists s b (add_pos one_pos a.reserve) a.reserve
  obtain ⟨M,f,x,y,w⟩ := weak_approx tx ty g
  have e := v.eventually (projected_flow_limit P tv α (fun z h => (w z h).1) hc γ)
    (projected_flow_limit P tv α (fun z h => (w z h).2) hc γ)
  have g₀ := (projected_limit k tv α x k.left).norm
  have g₁ := (projected_limit k tv α y k.right).norm
  rw [norm_zero] at g₀ g₁
  have u : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  obtain ⟨z,hz,p₀,p₁,p₂⟩ := (u.and (e.and ((g₀.eventually (gt_mem_nhds a.radius)).and
    (g₁.eventually (gt_mem_nhds a.radius))))).exists
  refine ⟨γ,hγ,l,⟨⟨(M z).J,fun l => |(M z).move l|,incident (M z) α,
    projected (M z) P V X α,projected (M z) P V Y α,fun _ => abs_nonneg _,
    projected_raw _ k hv tv a.scale.le,?_,?_,?_,⟨p₀,p₁,p₂⟩,?_,
    inner_boundary _ _ _ _ i j,inner_boundary _ _ _ _ i j⟩⟩⟩
  · rw [incident_total]
    exact a.cap
  · exact projected_support _ _ _ fun _ => face_compress hu hv k _
  · exact projected_support _ _ _ fun l => face_fixed k (face_each (M z) hy hv (f z hz) l)
  exact fun h => (h.elim i j).elim

end SlopeSufficiency
