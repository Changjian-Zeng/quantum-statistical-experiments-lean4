import LayerBounds
import LayerTrim
import LayerBox
import LayerScale
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

theorem box_alternative (h : Ordinary c g) (X Y : Packet L) (z : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      FixedLayers c X Y (exp z) θ ∨ (∃ n : ℕ, 0 < n ∧ LocalRays c X Y z K θ n) := by
  obtain ⟨x,_,hx,_,lo,_⟩ := packet_interval X
  obtain ⟨_,y,_,hy,_,hi⟩ := packet_interval Y
  let C := -log (x/y)
  let K := max 1 (C+z)
  have kp : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K,kp,fun θ ht hu => ?_⟩
  by_cases f : FixedLayers c X Y (exp z) θ
  · exact Or.inl f
  unfold FixedLayers at f
  push Not at f
  obtain ⟨n,hn,J,fj,nj,v,pos,gap⟩ := f
  rw [← Real.exp_nat_mul] at gap
  refine Or.inr ⟨n,hn,fun u unit => ?_⟩
  have e : exp (-C*n) = (x/y)^n := by
    rw [mul_comm,Real.exp_nat_mul,show -C = log (x/y) by simp [C],exp_log (div_pos hx hy)]
  obtain ⟨i,b,hb,ub,small,large⟩ := trim_selection v pos ht hu
    (show C+z ≤ K from le_max_right _ _) (fun i => by
      rw [e]; exact layer_gram h v hx hy lo hi i) gap u unit
  obtain ⟨U,s,l,nn,order,w,a⟩ := layer_scale h v i hb ub
  exact ⟨U,s,l,nn,order,w.trans_lt small,large.trans_eq (a _).symm⟩

def Restores (c : L → ℝ) (g : Packet L → ℝ) : Prop :=
  ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D → ∀ z : ℝ,
    exp z < symRadius c g X / symRadius c g Y → ∀ K : ℝ, 0 < K →
    (∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∃ n : ℕ, 0 < n ∧ LocalRays c X Y z K θ n) →
    NearSequence c g

theorem layer_choice (h : Ordinary c g) (r : Restores c g)
    (X Y : Packet L) [Nonempty X.D] [Nonempty Y.D] {z : ℝ}
    (hz : exp z < symRadius c g X / symRadius c g Y) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ FixedLayers c X Y (exp z) θ := by
  obtain ⟨K,hK,p⟩ := box_alternative h X Y z
  by_contra! fail
  have a := r X Y ‹_› ‹_› z hz K hK fun θ ht hu => (p θ ht hu).resolve_left (fail θ ht hu)
  obtain ⟨θ,ht,hu,v⟩ := layers_from_near h a
  apply fail θ ht hu
  intro n hn J fi ne f pos
  exact (rpow_le_rpow (pow_nonneg (exp_pos z).le n)
    (pow_le_pow_left₀ (exp_pos z).le hz.le n) ht.le).trans (v X Y ‹_› ‹_› n hn J f pos)

end RayForms
#print axioms RayForms.box_alternative
#print axioms RayForms.Restores
#print axioms RayForms.layer_choice
