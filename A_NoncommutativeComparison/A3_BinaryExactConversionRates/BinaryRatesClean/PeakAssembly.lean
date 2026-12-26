import ProfileData
import ProfilePoint
import PeakUniform
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

theorem select_steep (h : Ordinary c g) {ψ : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {b D η C : ℝ}
    (p : ∀ n, PeakData (ψ n) (N n) b D η C) (hn : Tendsto N atTop atTop)
    (r : ∀ n, Realized c g (ψ n)) : ∃ d : ℝ, 1 ≤ d ∧ Steep c g d := by
  obtain ⟨s,d,φ,hφ,peak,lim⟩ := peak_subsequence p
  let F := fun n => ψ (φ n)
  let M := fun n => N (φ n)
  let t := fun n => s (φ n)
  have pk (n : ℕ) : PeakAt (F n) (M n) b D (t n) := (peak (φ n)).1
  have up (n : ℕ) : t n < b/4 := (peak (φ n)).2.1
  have base (n : ℕ) : exp (η * M n) ≤ F n (exp (M n * (t n-b))) := (peak (φ n)).2.2
  have hm : Tendsto M atTop atTop := hn.comp hφ.tendsto_atTop
  have hd : 1 ≤ d := by
    refine peak_slope (p 0).hb (p 0).hd (p 0).he hm (fun n => (p (φ n)).hn)
      pk up base ?_ lim
    filter_upwards [peak_small (p 0).hb hm up] with n hn'
    exact (r (φ n)).rise h (exp_pos _) hn'
  refine ⟨d,hd,?_⟩
  intro I fi u hu ε he
  obtain ⟨n,hn'⟩ := peak_uniform (fun i => p (φ i)) hm pk up lim hd base u hu he
  let x := exp (M n * (t n-b))
  obtain ⟨W,ne,T,B,K,hk,hp,le,e⟩ := (r (φ n)).represents
  have a : envelope c g W T ≤ ε * profile c g W T B x := by
    apply (mul_le_mul_iff_right₀ hk).mp
    rw [mul_left_comm K,← e]
    exact le.trans hn'.2.1
  have l (i : I) : x/u i < 1 ∧ profile c g W T B (x/u i) ≤
      (u i ^ (-d)+ε) * profile c g W T B x := by
    refine ⟨(hn'.2.2 i).1,(mul_le_mul_iff_right₀ hk).mp ?_⟩
    rw [mul_left_comm K (u i ^ (-d)+ε),← e,← e]
    exact (hn'.2.2 i).2
  obtain ⟨B',ps,pb,q,z⟩ := profile_point (X:=W) hp (exp_pos _) hn'.1 a u hu l
  exact ⟨W,ne,T,B',ps,pb,q,z⟩

end RayForms
#print axioms RayForms.select_steep
