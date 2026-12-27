import Coherence.Reduction

namespace CatSepAnchor
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J G T R E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G] [Fintype T] [Fintype E] [Nonempty E]

omit [DecidableEq I] [DecidableEq J] [DecidableEq G] [Fintype I] [Fintype J] [Fintype G]
    [Nonempty E] in
lemma tensorSum (Z : E → Sq I) (M : Sq G) (z : E → ℂ) :
    (∑ i, z i • Z i) ⊗ₖ M = ∑ i, z i • (Z i ⊗ₖ M) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul,mul_assoc]

omit [DecidableEq I] [Fintype E] [Nonempty E] in
lemma normalized {X : E → Sq I} {Y : E → Sq J} {A : Sq I} {p : E → ℝ}
    {B : T → Matrix (I × G) (J × G) ℂ} {ρ : Sq G} (i₀ : E)
    (hn : ρ ≠ 0) (mass : ∀ i, 0 < p i) (grp : ∀ i, X i = p i • A)
    (steps : ∀ i, (∑ t, (B t)ᴴ * (X i ⊗ₖ (1 : Sq G)) * B t) * ((1 : Sq J) ⊗ₖ ρ) =
        Y i ⊗ₖ ρ) : ∃ D : Sq J, ∀ i, Y i = p i • D := by
  let M := (∑ t, (B t)ᴴ * (A ⊗ₖ (1 : Sq G)) * B t) * ((1 : Sq J) ⊗ₖ ρ)
  have e (i : E) : Y i ⊗ₖ ρ = p i • M := by
    rw [← steps, grp]
    simp only [M,smul_kronecker,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum]
  refine ⟨(p i₀)⁻¹ • Y i₀,fun i => tensorCancel hn ?_⟩
  rw [smul_kronecker, smul_kronecker, e, e, inv_smul_smul₀ (mass i₀).ne']

omit [DecidableEq I] [Nonempty E] in
lemma linearTransfer {X : E → Sq I} {Y : E → Sq J}
    {V : T → Matrix (J × G) (I × G) ℂ} {B : T → Matrix (I × G) (J × G) ℂ} {ρ : Sq G}
    (hn : ρ ≠ 0)
    (steps : ∀ i, (∑ t, V t * (X i ⊗ₖ (1 : Sq G)) * B t) * ((1 : Sq J) ⊗ₖ ρ) = Y i ⊗ₖ ρ)
    (z : E → ℂ) (hz : (∑ i, z i • X i) = 0) : (∑ i, z i • Y i) = 0 := by
  apply tensorCancel hn
  rw [tensorSum, zero_kronecker]
  simp only [← steps, Matrix.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  have u : (∑ i, z i • (X i ⊗ₖ (1 : Sq G))) = 0 := by
    rw [← tensorSum,hz,zero_kronecker]
  have zt := congrArg (fun C => V t * C * B t * ((1 : Sq J) ⊗ₖ ρ)) u
  simpa only [Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul, Matrix.mul_zero,
    Matrix.zero_mul] using zt

omit [Nonempty E] in
theorem groupResult [Nonempty G] {X : E → Sq I} {Y : E → Sq J}
    {H : E → Sq G} {V : T → Matrix (J × G) (I × G) ℂ} {P A : Sq I} {Q : Sq J}
    (i₀ : E) (p : E → ℝ)
    (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (pr : ∀ t, (P ⊗ₖ (1 : Sq G)) * ((V t)ᴴ * (Q ⊗ₖ (1 : Sq G))) =
      (V t)ᴴ * (Q ⊗ₖ (1 : Sq G)))
    (hx : ∀ i, (X i).PosSemidef)
    (mass : ∀ i, 0 < p i) (grp : ∀ i, P * X i * P = p i • A)
    (unit : H i₀ = 1) (ph : ∀ i, (H i).PosDef)
    (eq : ∀ i, act V (X i ⊗ₖ H i) = Y i ⊗ₖ H i) :
    (∃ D : Sq J, ∀ i, Q * Y i * Q = p i • D) ∧
    ∀ z : E → ℂ, (∑ i, z i • (X i * P)) = 0 → (∑ i, z i • (Y i * Q)) = 0 := by
  obtain ⟨ρ,hn,u⟩ := reduceGroup i₀ hp hq (fun _ => rfl) pr hx mass grp unit ph eq
  exact ⟨normalized i₀ hn mass grp (fun i => (u i).2),linearTransfer hn (fun i => (u i).1)⟩

variable {X : R → Sq I} {Y : R → Sq J} {K : R → Sq G}
  {U : T → Matrix (J × G) (I × G) ℂ} {P A : Sq I} {Q : Sq J}

/-- Any finite Kraus family satisfying the return equations preserves both
normalized outer compressions and every groupwise complex column relation. -/
theorem necessary (o : R) (f : E → R) (p : E → ℝ) (hx : ∀ i, (X i).PosSemidef)
    (hp : KernelProj (X o) P) (hq : KernelProj (Y o) Q)
    (mass : ∀ i, 0 < p i) (grp : ∀ i, P * X (f i) * P = p i • A)
    (hk : ∀ i, (K i).PosSemidef) (ht : ∀ i, (K i).trace = 1)
    (hs : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
    (eq : ∀ i, act U (X i ⊗ₖ K i) = Y i ⊗ₖ K i) :
    (∃ D : Sq J, ∀ i, Q * Y (f i) * Q = p i • D) ∧
    ∀ z : E → ℂ, (∑ i, z i • (X (f i) * P)) = 0 → (∑ i, z i • (Y (f i) * Q)) = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty E›
  obtain ⟨d,H,V,hd,unit,ph,e⟩ := whiten (f i₀) hk ht hs eq
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have pr := anchorKill hp hq (fun _ => rfl) (hx o) (ph o) (e o)
  exact groupResult (H := H ∘ f) (X := X ∘ f) (Y := Y ∘ f) i₀ p hp.1 hq.1 pr
    (fun i => hx (f i)) mass grp unit (fun i => ph (f i)) (fun i => e (f i))

theorem zeroOuter (o i : R) (hx : ∀ i, (X i).PosSemidef)
    (hp : KernelProj (X o) P) (hq : KernelProj (Y o) Q)
    (zeroMass : (P * X i * P).trace = 0)
    (hk : ∀ i, (K i).PosSemidef) (ht : ∀ i, (K i).trace = 1)
    (hs : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
    (eq : ∀ i, act U (X i ⊗ₖ K i) = Y i ⊗ₖ K i) :
    Y i * Q = 0 := by
  have z : X i * P = 0 := killGram (hx i) ((hx i).conjTranspose_mul_mul_same P
    |>.trace_eq_zero_iff.mp (by rw [hp.1.eq,zeroMass]))
  have h := necessary o (fun _ : Unit => i) (fun _ => 1) hx hp hq
    (fun _ => zero_lt_one) (A := P * X i * P) (fun _ => (one_smul ℝ _).symm) hk ht hs eq
  simpa using h.2 (fun _ => 1) (by simp [z])

theorem repeated (i j : R) (hx : ∀ i, (X i).PosSemidef) (same : X i = X j)
    (hk : ∀ i, (K i).PosSemidef) (ht : ∀ i, (K i).trace = 1)
    (hs : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
    (eq : ∀ i, act U (X i ⊗ₖ K i) = Y i ⊗ₖ K i) : Y i = Y j := by
  obtain ⟨d,H,V,hd,unit,ph,e⟩ := whiten i hk ht hs eq
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let f : Bool → R := fun a => if a then j else i
  have grp (a : Bool) : (1 : Sq I) * X (f a) * 1 = (1 : ℝ) • X i := by
    cases a <;> simp [f,same]
  have h := groupResult (H := H ∘ f) (X := X ∘ f) (Y := Y ∘ f) (V := V)
    false (fun _ => 1) (P := 1) (Q := 1) isHermitian_one isHermitian_one
    (by simp) (fun a => hx (f a)) (fun _ => zero_lt_one) grp
    unit (fun a => ph (f a)) (fun a => e (f a))
  obtain ⟨D,hD⟩ := h.1
  simpa [f] using (hD false).trans (hD true).symm

end CatSepAnchor
