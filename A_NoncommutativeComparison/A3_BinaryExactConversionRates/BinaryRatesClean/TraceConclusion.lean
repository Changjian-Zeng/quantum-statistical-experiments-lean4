import DirectTrace

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

theorem peak_transport {D E : Type} [Fintype D] [Fintype E] [Nonempty D] [Nonempty E]
    {x : D → ℝ} {y : E → ℝ} (e : D ≃ E) (h : ∀ i, x i = y (e i)) : peak x = peak y := by
  apply le_antisymm
  · exact peak_le fun i => (h i).trans_le (le_peak y (e i))
  · apply peak_le
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact (h i).symm.trans_le (le_peak x i)

variable [Fintype L]

theorem peak_tensor_law (r : Ordinary v g) (X Y : Packet L) [Nonempty X.D] [Nonempty Y.D] :
    symRadius v g (X.prod Y) ^ (∑ i, v i) =
      symRadius v g X ^ (∑ i, v i) * symRadius v g Y ^ (∑ i, v i) := by
  have : Nonempty (X.prod Y).D := inferInstanceAs (Nonempty (X.D × Y.D))
  obtain ⟨x,px,_,hx,ex,_⟩ := trace_list r X
  obtain ⟨y,py,_,hy,ey,_⟩ := trace_list r Y
  obtain ⟨z,pz,_,hz,ez,_⟩ := trace_list r (X.prod Y)
  obtain ⟨e,f⟩ := Matches.product px py pz hx hy hz
  rw [ex,ey,ez,← peak_prod px py]
  exact peak_transport e f

theorem peak_sum_law (r : Ordinary v g) (X Y : Packet L) [Nonempty X.D] [Nonempty Y.D] :
    symRadius v g (X.sum Y) ^ (∑ i, v i) =
      max (symRadius v g X ^ (∑ i, v i)) (symRadius v g Y ^ (∑ i, v i)) := by
  have : Nonempty (X.sum Y).D := inferInstanceAs (Nonempty (X.D ⊕ Y.D))
  obtain ⟨x,px,_,hx,ex,_⟩ := trace_list r X
  obtain ⟨y,py,_,hy,ey,_⟩ := trace_list r Y
  obtain ⟨z,pz,_,hz,ez,_⟩ := trace_list r (X.sum Y)
  obtain ⟨e,f⟩ := Matches.sum px py pz hx hy hz
  rw [ex,ey,ez,← peak_sum x y]
  exact peak_transport e f

#check ordinary_radius
#check trace_list
#check matches_projection
#check Matches.unique
#check Matches.product
#check Matches.sum

end TraceStates
#print axioms TraceStates.peak_transport
#print axioms TraceStates.peak_tensor_law
#print axioms TraceStates.peak_sum_law
