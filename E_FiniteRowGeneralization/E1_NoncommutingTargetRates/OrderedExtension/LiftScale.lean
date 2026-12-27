import LiftMixture

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 2500000
variable {T : Type} {X : States T}

structure Scale (X : States T) where
  f : States T → ℝ
  hf : Stable X f
  p : ℝ → ℝ
  d : ℝ
  mono : StrictMono p
  zero : p 0 = 0
  one : p 1 = 1
  multiplicative : ∀ a b, p (a+b) = p a + p b + d * p a * p b
  pos : ∀ a, 0 < 1+d*p a
  affine : AffineRule (fun Y => p (f Y))

def V (s : Scale X) (A : System T) := s.p (score s.f A)
def J (s : Scale X) (A : System T) := 1 + s.d * V s A
def U (_s : Scale X) := mass X

variable (s : Scale X)

theorem val_mono {A B : System T} (h : reaches A B) : V s A ≤ V s B :=
  s.mono.monotone (score_mono s.hf h)

theorem val_prod (A B : System T) : V s (A*B) = V s A + V s B + s.d * V s A * V s B := by
  unfold V
  rw [score_prod s.hf,s.multiplicative]

theorem val_one : V s 1 = 0 := by
  unfold V
  rw [score_one s.hf,s.zero]

theorem val_source : V s (U s) = 1 := by
  rw [U,V,score_record s.hf]
  exact (congrArg s.p s.hf.unit).trans s.one

theorem val_ray (a : T → ℝ) (hp : ∀ i, 0 < a i)
    : V s (state (ray a hp)) = 0 := by
  rw [V,ray_zero s.hf,s.zero]

theorem val_projection (A : System T) : V s (mass (rep A)) = V s A :=
  congrArg s.p (score_record s.hf _)

theorem J_pos (A : System T) : 0 < J s A := s.pos _

theorem J_product (A B : System T) : J s (A*B) = J s A * J s B := by
  unfold J
  rw [val_prod]
  ring

theorem val_half {A B : System T} (h : totalMass A = totalMass B) :
    V s (A+B) = (V s A + V s B)/2 := by
  have e := s.affine (1/2) ⟨by norm_num,by norm_num⟩ (rep A) (rep B)
  change s.p (s.f (blend _ (rep A) (rep B))) = (1-1/2)*V s A + (1/2)*V s B at e
  rw [V,score_half s.hf h,e]
  ring

theorem val_exchange {A B C D : System T} (h : totalMass A = totalMass B)
    (k : totalMass C = totalMass D) :
    V s (A+C) - V s (B+C) = V s (A+D) - V s (B+D) := by
  have a := val_half s (A := A+C) (B := B+D) (by rw [total_sum,total_sum,h,k])
  have b := val_half s (A := A+D) (B := B+C) (by rw [total_sum,total_sum,h,k])
  rw [show A+C+(B+D) = A+D+(B+C) by ac_rfl] at a
  linarith

theorem val_scaled {A B : System T} {p : ℝ} (hp : p ∈ MixtureScale.J)
    (ha : totalMass A = fun _ => p) (hb : totalMass B = fun _ => 1-p) :
    V s (A+B) = (1-p)*V s B + p*V s A := by
  rw [sum_record hp ha hb,V,score_record s.hf]
  exact s.affine p ⟨hp.1.le,hp.2.le⟩ (rep B) (rep A)

end PacketSystems.Lift
