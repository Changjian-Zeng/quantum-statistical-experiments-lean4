import ArcTrace

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

theorem centered_agreement {a b c e : ℝ} {W V G H J K : BoundaryCircle → Space d}
    (u : CircleFactor W G H a b) (v : CircleFactor V J K c e)
    (hw : ∀ᵐ t ∂circleLaw, W t = V t)
    (hg : diskMatrix G 0 = 1) (hj : diskMatrix J 0 = 1) :
    ∀ᵐ t ∂circleLaw, G t = J t := by
  have h : ∀ᵐ t ∂circleLaw, (G t)ᴴ * G t = (J t)ᴴ * J t := by
    filter_upwards [u.weight, v.weight, hw] with t ht hs he
    exact ht.trans (he.trans hs.symm)
  obtain ⟨U, _, hu⟩ := boundary_uniqueness u.regular.1 u.regular.2
    v.regular.1 v.regular.2 h u.unit v.unit
  have h₀ := disk_zero_left u.forward U hu
  rw [hj, hg, Matrix.mul_one] at h₀
  filter_upwards [hu] with t ht
  rw [ht, ← h₀, Matrix.one_mul]

theorem line_forward_agreement (S T : LineData d) (h : S.P = T.P) :
    ∀ᵐ t ∂circleLaw, S.forward t = T.forward t := by
  have center (P : LineData d) : diskMatrix (fun t => (P.forward t)ᵀ) 0 = 1 := by
    have hc := P.pair.origin.1
    rw [stripMatrix, stripCoordinate_zero] at hc
    change (diskMatrix P.forward 0)ᵀ = 1
    rw [hc, transpose_one]
  have hw : ∀ᵐ t ∂circleLaw, (circleData S.P t)ᵀ = (circleData T.P t)ᵀ := by
    rw [h]
    exact Eventually.of_forall fun _ => rfl
  have he := centered_agreement S.pair.transposed T.pair.transposed hw (center S) (center T)
  exact he.mono fun _ ht => Matrix.transpose_injective ht

theorem edge_agreement (S T : LineData d) (h : S.P = T.P) :
    ∀ᵐ u : ℝ ∂volume, edgeForward S u = edgeForward T u := by
  unfold edgeForward
  exact arcInverse_ae (p := fun t => S.forward t = T.forward t) (line_forward_agreement S T h)

theorem edge_off (S T : LineData d) (h : S.P = T.P) :
    ∀ᵐ u : ℝ ∂volume, T.P u = 1 → edgeBackward S u = (edgeForward T u)ᴴ := by
  filter_upwards [edge_agreement S T h, edge_traces S, edge_traces T] with u hu hs ht
  intro e
  have hi := hs.2.2.2.1
  have hg := ht.2.2.2.2
  rw [hu] at hi
  rw [e] at hg
  calc
    edgeBackward S u = edgeBackward S u * (edgeForward T u * (edgeForward T u)ᴴ) := by
      rw [hg, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]

end LieMemory
