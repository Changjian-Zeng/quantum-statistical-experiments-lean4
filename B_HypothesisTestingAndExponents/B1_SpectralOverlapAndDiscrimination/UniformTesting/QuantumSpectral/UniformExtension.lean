import QuantumSpectral.UniformAuxiliary

/-! An auxiliary density may vary with the label. If every core row has
a common auxiliary realization, it changes neither finite-block minimax
testing nor the pair formula. Neither enlarged family needs to commute. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology
variable {m k : ℕ} {S R : Set (Space m)} {U V : Set (Space (m*k))}
    {τ : Space k}

def AuxiliaryCover (S : Set (Space m)) (U : Set (Space (m*k))) (τ : Space k) : Prop :=
  (∀ Z ∈ U, ∃ X ∈ S, ∃ A : Space k, A.PosSemidef ∧ A.trace = 1 ∧ Z = matTensor X A) ∧
  (∀ X ∈ S, matTensor X τ ∈ U)

private theorem auxiliary_risk {n : ℕ} (X Y : Space m) (A B : Space k)
    (ha : A.trace = 1) (d r : ℝ)
    (E : Space (m^n)) (T : Space ((m*k)^n))
    (l : (matTensorPow (matTensor X A) n * T).trace = (matTensorPow X n * E).trace)
    (h : (matTensorPow (matTensor Y B) n * T).trace = (matTensorPow Y n * E).trace) :
    risk ((scale d n : ℂ) • matTensorPow (matTensor X A) n)
      ((scale r n : ℂ) • matTensorPow (matTensor Y B) n) T =
    risk ((scale d n : ℂ) • matTensorPow X n) ((scale r n : ℂ) • matTensorPow Y n) E := by
  simp only [risk,Matrix.smul_mul,trace_smul,Matrix.mul_sub,trace_sub,
    l,h,matTensorPow_trace,matTensor_trace,ha,mul_one]

def AuxiliaryImage (S : Set (Space m)) (U : Set (Space (m*k))) : Prop :=
  ∀ Z ∈ U, ∃ X ∈ S, ∃ A : Space k, A.PosSemidef ∧ A.trace = 1 ∧ Z = matTensor X A

theorem allows_auxiliary_up (us : AuxiliaryImage S U) (vr : AuxiliaryImage R V)
    (d r : ℝ) (n : ℕ) (c : ℝ) (a : Allows (blockRows S d n) (blockRows R r n) c) :
    Allows (blockRows U d n) (blockRows V r n) c := by
  obtain ⟨E,he,h⟩ := a
  obtain ⟨T,ht,g⟩ := auxiliary_up E he k
  refine ⟨T,ht,?_⟩
  rintro _ ⟨Z,hZ,rfl⟩ _ ⟨W,hW,rfl⟩
  obtain ⟨X,hX,A,_,ta,rfl⟩ := us Z hZ
  obtain ⟨Y,hY,B,_,tb,rfl⟩ := vr W hW
  rw [auxiliary_risk X Y A B ta d r E T (g X A ta) (g Y B tb)]
  exact h _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩

variable (hp : τ.PosSemidef) (tr : τ.trace = 1)
    (us : AuxiliaryCover S U τ) (vr : AuxiliaryCover R V τ)
include hp tr us vr

theorem allows_auxiliary (d r : ℝ) (n : ℕ) (c : ℝ) :
    Allows (blockRows U d n) (blockRows V r n) c ↔
      Allows (blockRows S d n) (blockRows R r n) c := by
  constructor
  · rintro ⟨T,ht,h⟩
    obtain ⟨E,he,g⟩ := auxiliary_down τ hp tr T ht
    refine ⟨E,he,?_⟩
    rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩
    rw [← auxiliary_risk X Y τ τ tr d r E T (g X) (g Y)]
    exact h _ ⟨_,us.2 X hX,rfl⟩ _ ⟨_,vr.2 Y hY,rfl⟩
  exact allows_auxiliary_up us.1 vr.1 d r n c

theorem blockLoss_auxiliary (d r : ℝ) (n : ℕ) :
    blockLoss U V d r n = blockLoss S R d r n := by
  unfold blockLoss loss
  exact congrArg sInf (Set.ext fun c => allows_auxiliary hp tr us vr d r n c)

omit us vr in
theorem pair_auxiliary (X Y : Space m) (d r : ℝ) (n : ℕ) :
    blockLoss {matTensor X τ} {matTensor Y τ} d r n = blockLoss {X} {Y} d r n := by
  have cover (Z : Space m) : AuxiliaryCover {Z} {matTensor Z τ} τ := by
    constructor
    · rintro A (rfl : A = matTensor Z τ)
      exact ⟨Z,rfl,τ,hp,tr,rfl⟩
    · rintro A (rfl : A = Z)
      exact rfl
  exact blockLoss_auxiliary hp tr (cover X) (cover Y) d r n

theorem auxiliary_hardest (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
    (cs : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (cr : ∀ X ∈ R, ∀ Y ∈ R, X * Y = Y * X) (d r : ℝ) :
    ∃ X ∈ U, ∃ Y ∈ V, ∃ v : ℝ,
      Tendsto (fun n : ℕ => (blockLoss {X} {Y} d r n)^(1/(n:ℝ))) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ => (blockLoss U V d r n)^(1/(n:ℝ))) atTop (𝓝 v) ∧
      ∀ n : ℕ, 0 < n → blockLoss U V d r n ≤ 32 * ((n:ℝ)+1)^(2*m) * v^n := by
  obtain ⟨x,y,v,p,q,h⟩ := uniform_hardest ks kr ns nr hs hr cs cr d r
  refine ⟨_,us.2 _ x.property,_,vr.2 _ y.property,v,?_⟩
  simp only [blockLoss_auxiliary hp tr us vr d r,pair_auxiliary hp tr]
  exact ⟨p,q,h⟩

end QuantumSpectral

#print axioms QuantumSpectral.AuxiliaryCover
#print axioms QuantumSpectral.AuxiliaryImage
#print axioms QuantumSpectral.allows_auxiliary_up
#print axioms QuantumSpectral.allows_auxiliary
#print axioms QuantumSpectral.blockLoss_auxiliary
#print axioms QuantumSpectral.pair_auxiliary
#print axioms QuantumSpectral.auxiliary_hardest
