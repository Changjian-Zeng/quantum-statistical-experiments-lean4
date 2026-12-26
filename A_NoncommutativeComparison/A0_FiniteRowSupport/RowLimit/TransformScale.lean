import TransformMinor

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}

structure Scale (X : Table T) where
  hx : shared X
  f : Table T → ℝ
  hf : Stable X f
  p : ℝ → ℝ
  d : ℝ
  mono : StrictMono p
  zero : p 0 = 0
  one : p 1 = 1
  multiplicative : ∀ a b, p (a+b) = p a + p b + d * p a * p b
  pos : ∀ a, 0 < 1+d*p a
  affine : AffineRule X (fun Y => p (f Y))

def V (s : Scale X) (A : System X) := s.p (score s.f A)
def J (s : Scale X) (A : System X) := 1 + s.d * V s A
def U [Fintype T] (s : Scale X) := record (⟨X,domain_origin s.hx⟩ : Laws X)

variable [Fintype T] (s : Scale X)

omit [Fintype T] in
theorem val_mono {A B : System X} (h : reaches A B) : V s A ≤ V s B :=
  s.mono.monotone (score_mono s.hf.toNormalized h)

theorem val_prod (A B : System X) : V s (A*B) = V s A + V s B + s.d * V s A * V s B := by
  unfold V
  rw [score_prod s.hf.toNormalized s.hx,s.multiplicative]

theorem val_one : V s 1 = 0 := by
  unfold V
  rw [score_one s.hf.toNormalized s.hx,s.zero]

theorem val_source : V s (U s) = 1 := by
  rw [U,V,score_record s.hf.toNormalized]
  exact (congrArg s.p s.hf.unit).trans s.one

theorem val_ray (a : T → ℝ) (hp : ∀ i, 0 < a i)
    (he : ∀ i j, X.row i = X.row j → a i = a j) :
    V s (state (ray X a hp he)) = 0 := by
  rw [V,ray_zero s.hf.toNormalized s.hx,s.zero]

omit [Fintype T] in
theorem val_projection (A : System X) : V s (record (rep A)) = V s A :=
  congrArg s.p (score_record s.hf.toNormalized _)

omit [Fintype T] in
theorem J_pos (A : System X) : 0 < J s A := s.pos _

theorem J_product (A B : System X) : J s (A*B) = J s A * J s B := by
  unfold J
  rw [val_prod]
  ring

theorem val_half {A B : System X} (h : totalMass A = totalMass B) :
    V s (A+B) = (V s A + V s B)/2 := by
  have e := s.affine (1/2) ⟨by norm_num,by norm_num⟩ (rep A) (rep B)
  change s.p (s.f (blend _ (rep A) (rep B)).val) = (1-1/2)*V s A + (1/2)*V s B at e
  rw [V,score_half s.hx s.hf.toNormalized h,e]
  ring

theorem val_exchange {A B C D : System X} (h : totalMass A = totalMass B)
    (k : totalMass C = totalMass D) :
    V s (A+C) - V s (B+C) = V s (A+D) - V s (B+D) := by
  have a := val_half s (A := A+C) (B := B+D) (by rw [total_sum,total_sum,h,k])
  have b := val_half s (A := A+D) (B := B+C) (by rw [total_sum,total_sum,h,k])
  rw [show A+C+(B+D) = A+D+(B+C) by ac_rfl] at a
  linarith

omit [Fintype T] in
theorem val_scaled {A B : System X} {p : ℝ} (hp : p ∈ MixtureScale.J)
    (ha : totalMass A = fun _ => p) (hb : totalMass B = fun _ => 1-p) :
    V s (A+B) = (1-p)*V s B + p*V s A := by
  rw [sum_record hp ha hb,V,score_record s.hf.toNormalized]
  exact s.affine p ⟨hp.1.le,hp.2.le⟩ (rep B) (rep A)

end RowTransform

#print axioms RowTransform.Scale
#print axioms RowTransform.V
#print axioms RowTransform.J
#print axioms RowTransform.U
#print axioms RowTransform.val_mono
#print axioms RowTransform.val_prod
#print axioms RowTransform.val_one
#print axioms RowTransform.val_source
#print axioms RowTransform.val_ray
#print axioms RowTransform.val_projection
#print axioms RowTransform.J_pos
#print axioms RowTransform.J_product
#print axioms RowTransform.val_half
#print axioms RowTransform.val_exchange
#print axioms RowTransform.val_scaled
