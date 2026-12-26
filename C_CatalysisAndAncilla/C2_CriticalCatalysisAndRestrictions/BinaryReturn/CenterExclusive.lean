import CenterFace

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {s : ℝ → ℝ} {r h : ℝ}


variable {p d : ℝ}

/-- A first-row-only outcome gives an interior shift on the combined output support. -/
theorem exclusive_near (hp : 0 < p) (hd : 0 < d)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L R : Matrix O O ℂ,
      L.IsHermitian → R.IsHermitian → InFace (U+V) L → InFace (U+V) R →
      InFace V R → ‖L‖ < δ → ‖R‖ < δ →
      Correctable p 0 d V ((p*(d/2)) • (U-V) + L) R := by
  obtain ⟨a,ha,z⟩ := face_near_ne p 0 (half_pos hd) (hu.add hv)
    (by rw [trace_add,tu,tv]; norm_num)
  obtain ⟨b,hb,w⟩ := face_near p 0 hd hv tv
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro L R hl hr l r h x y
  have c := z L R hl hr l r (lt_min_iff.mp x).1 (lt_min_iff.mp y).1
  have k := w 0 R isHermitian_zero hr (fun _ _ => Matrix.mul_zero _) h
    (by rwa [norm_zero]) (lt_min_iff.mp y).2
  refine ⟨?_,?_⟩
  · have e : d • V + increase p 0 ((p*(d/2)) • (U-V) + L) R =
        (d/2) • (U+V) + increase p 0 L R := by
      simp only [increase,sub_zero,one_smul,add_sub_assoc,smul_add,mul_smul,inv_smul_smul₀ hp.ne']
      module
    rw [e]
    exact c.1
  simpa only [decrease,zero_smul,sub_zero] using k.2

end FlagSplice
