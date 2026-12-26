import MixtureRange

noncomputable section
namespace FlagMixture
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagCriteria
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1400000

variable {I O L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype L] [DecidableEq L] {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {d : ℝ}

def Path (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → HasPureReturn X Y (blend d U V) V

theorem restrict_extended (W : Matrix O L ℂ) (hw : Wᴴ * W = 1)
    (u : U = W * (Wᴴ * U * W) * Wᴴ) (v : V = W * (Wᴴ * V * W) * Wᴴ)
    (h : Extended (Pure X Y) U V) : Extended (Pure X Y) (Wᴴ * U * W) (Wᴴ * V * W) := by
  intro δ hδ
  obtain ⟨D,f,e,F,T,hf,hT,tT,b,t⟩ := h δ hδ
  have a (Z : Matrix O O ℂ) (z : Z = W * (Wᴴ * Z * W) * Wᴴ) :
      F * W * (Wᴴ * Z * W) * (F * W)ᴴ = F * Z * Fᴴ := by
    rw [conjTranspose_mul,Matrix.mul_assoc F W,
      ← Matrix.mul_assoc (F * (W * (Wᴴ * Z * W))) Wᴴ,Matrix.mul_assoc F _ Wᴴ,← z]
  refine ⟨D,f,e,F*W,T,?_,hT,tT,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ,hf,Matrix.one_mul,hw]
  · rwa [a U u]
  rwa [a V v]

theorem path_of_extended (hx : X.PosSemidef) (e : Exclusive X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : Extended (Pure X Y) U V) : Path X Y U V := by
  obtain ⟨S,W,m,_,hm,hw,k,c⟩ := spectral_range (hu.add hv) (by rw [trace_add,tu,tv]; norm_num)
  have u := restrict_pair hu hv W c
  have v := restrict_pair hv hu W (by rwa [add_comm])
  have a := hu.conjTranspose_mul_mul_same W
  have b := hv.conjTranspose_mul_mul_same W
  have tr (Z : Matrix O O ℂ) (z : Z = W * (Wᴴ * Z * W) * Wᴴ) (t : Z.trace = 1) :
      (Wᴴ * Z * W).trace = 1 := by
    have l : (W * (Wᴴ * Z * W) * Wᴴ).trace = 1 := z ▸ t
    rwa [trace_mul_cycle W,hw,Matrix.one_mul] at l
  have f := (pure_iff a (tr U u tu)).mp (restrict_extended W hw u v h)
  rw [Matrix.mul_add,Matrix.add_mul] at k
  intro d hd hd'
  have g := path_interior hx e tx ty a b (tr U u tu) (tr V v tv) hm k f hd hd'
  apply post_pure g
  have l : W * blend d (Wᴴ * U * W) (Wᴴ * V * W) * Wᴴ = blend d U V := by
    rw [blend,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,← u,← v,blend]
  have q := embed_channel W hw (blend d (Wᴴ * U * W) (Wᴴ * V * W)) (Wᴴ * V * W)
  rwa [l,← v] at q

theorem extended_of_path (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1)
    (p : Path X Y U V) : Extended (Pure X Y) U V := by
  apply (pure_iff hu tu).mpr
  intro δ hδ
  let d := min δ (1/2)
  have a : 0 < d := lt_min hδ (by norm_num)
  have b : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨blend d U V,(hu.smul (sub_nonneg.mpr b.le)).add (hv.smul a.le),?_,?_,p d a b⟩
  · simp only [blend,trace_add,trace_smul,tu,tv,← add_smul,sub_add_cancel,one_smul]
  have e : blend d U V - U = d • V - d • U := by
    rw [blend,sub_smul,one_smul]
    abel
  have t := trace_abs_difference (hv.smul a.le) (hu.smul a.le)
  simp only [trace_smul,Complex.real_smul,Complex.ofReal_re,tu,tv,mul_one] at t
  rw [e]
  exact le_trans (by linarith only [t] : _ ≤ d) (min_le_left _ _)

/-- The exclusive row need only have nonzero mass on the kernel of the fixed row. -/
theorem path_iff (hx : X.PosSemidef) (e : Exclusive X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    Extended (Pure X Y) U V ↔ Path X Y U V :=
  ⟨path_of_extended hx e tx ty hu hv tu tv,extended_of_path hu hv tu tv⟩

theorem crossing (hx : X.PosSemidef) (e : ¬ Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    Extended (Pure X Y) U V ↔ Path X Y U V := by
  have k : ¬ ∀ v, Y *ᵥ v = 0 → X *ᵥ v = 0 := fun z => e (Or.inl z)
  push Not at k
  exact path_iff hx k tx ty hu hv tu tv

end FlagMixture
