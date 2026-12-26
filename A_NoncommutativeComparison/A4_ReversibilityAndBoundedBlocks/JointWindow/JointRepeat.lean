import JointLoss
import PoweredRows

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker Topology
variable {h d f b c p q : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
  {r : ℝ} {A : Fin h → Space b} {B : Fin h → Space c}

theorem joint_channel_exact (X : Fin h → Space d) (Y : Fin h → Space f) {q p : ℕ}
    {F : Matrix (Word d q) (Word d q) ℂ →ₗ[ℂ] Matrix (Word f p) (Word f p) ℂ}
    (hF : JointTransport.Channel F)
    (h : ∀ i, F (JointPowers.copies (X i) q) = JointPowers.copies (Y i) p) :
    Exact (copies X q) (copies Y p) := by
  obtain ⟨K,hk,hk'⟩ := hF.2.2
  let e := (Fintype.equivFin (Word d q × Word f p)).symm
  let Φ : CPTPMap (Word d q) (Word f p) := {
    krausLen := Fintype.card (Word d q × Word f p)
    kraus := fun j => K (e j)
    trace_preserving := (e.sum_comp (fun j => (K j)ᴴ * K j)).trans hk' }
  refine ⟨Φ,fun i => ?_⟩
  exact (e.sum_comp (fun j => K j * copies X q i * (K j)ᴴ)).trans
    ((hk _).symm.trans (h i))

def ExchangeBlocks (X : Fin h → Space d) (Y : Fin h → Space f) (r : ℝ) : Prop :=
  ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧ p ≤ d - 1 ∧ q ≤ f - 1 ∧
    r = (p:ℝ)/q ∧ Exact (copies X q) (copies Y p) ∧ Exact (copies Y p) (copies X q)

def OrdinarySeq (X : Fin h → Space d) (Y : Fin h → Space f) (r : ℝ) : Prop :=
  ∃ N M : ℕ → ℕ, Tendsto N atTop atTop ∧
    Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 r) ∧
    ∀ j, Exact (copies X (N j)) (copies Y (M j))

def SpecifiedSeq (X : Fin h → Space d) (Y : Fin h → Space f) (A : Fin h → Space b)
    (r : ℝ) : Prop :=
  ∃ N M : ℕ → ℕ, Tendsto N atTop atTop ∧
    Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 r) ∧
    ∀ j, Exact (fun i => copies X (N j) i ⊗ₖ A i) (fun i => copies Y (M j) i ⊗ₖ A i)

def VaryingSeq (X : Fin h → Space d) (Y : Fin h → Space f) (r : ℝ) : Prop :=
  ∃ N M : ℕ → ℕ, Tendsto N atTop atTop ∧
    Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 r) ∧
    ∀ j, ∃ k, Cross true X Y (N j) (M j) k

theorem OrdinarySeq.specified (seq : OrdinarySeq X Y r) (A : Fin h → Space b) :
    SpecifiedSeq X Y A r := by
  obtain ⟨N,M,hn,hm,he⟩ := seq
  have id : Exact A A := ⟨CPTPMap.id _,fun i => CPTPMap.id_apply _⟩
  exact ⟨N,M,hn,hm,fun j => exact_kron (he j) id⟩

theorem OrdinarySeq.varying (h : OrdinarySeq X Y r) : VaryingSeq X Y r := by
  obtain ⟨N,M,hn,hm,he⟩ := h
  refine ⟨N,M,hn,hm,fun j => ?_⟩
  obtain ⟨k,hk,h₁|⟨h₂,_⟩⟩ := cross_plain (he j)
  · exact ⟨k,hk,Or.inl h₁⟩
  contradiction

theorem SpecifiedSeq.varying (h : SpecifiedSeq X Y A r) (ha : Admissible A) :
    VaryingSeq X Y r := by
  obtain ⟨N,M,hn,hm,he⟩ := h
  exact ⟨N,M,hn,hm,fun j => cross_return ha (he j)⟩

theorem repeated_ordinary (hx : ∀ i, IsFaithfulState (X i))
    (hq : 0 < q) (he : Exact (copies X q) (copies Y p)) :
    OrdinarySeq X Y ((p:ℝ)/q) := by
  refine ⟨fun j => q*(j+1),fun j => p*(j+1),?_,?_,fun j => repeat_exact hx he (j+1)⟩
  · apply tendsto_atTop_mono _ tendsto_id
    intro j
    exact (Nat.le_succ j).trans (Nat.le_mul_of_pos_left (j+1) hq)
  · refine tendsto_const_nhds.congr (fun j => ?_)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact (mul_div_mul_right _ _ (by positivity : (j:ℝ)+1 ≠ 0)).symm

theorem ExchangeBlocks.ordinary (ex : ExchangeBlocks X Y r)
    (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i)) :
    OrdinarySeq X Y r ∧ OrdinarySeq Y X r⁻¹ := by
  obtain ⟨p,q,hp,hq,_,_,_,hr,F,R⟩ := ex
  rw [hr,inv_div]
  exact ⟨repeated_ordinary hx hq F,repeated_ordinary hy hp R⟩

theorem ExchangeBlocks.specified (ex : ExchangeBlocks X Y r)
    (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (A : Fin h → Space b) (B : Fin h → Space c) :
    SpecifiedSeq X Y A r ∧ SpecifiedSeq Y X B r⁻¹ := by
  obtain ⟨F,R⟩ := ex.ordinary hx hy
  exact ⟨F.specified A,R.specified B⟩

theorem ExchangeBlocks.varying (ex : ExchangeBlocks X Y r)
    (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i)) :
    VaryingSeq X Y r ∧ VaryingSeq Y X r⁻¹ := by
  obtain ⟨F,R⟩ := ex.ordinary hx hy
  exact ⟨F.varying,R.varying⟩

open scoped Matrix.Norms.L2Operator

theorem VaryingSeq.equal (seq : VaryingSeq X Y r) (k : VaryingSeq Y X r⁻¹)
    (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (hr : 0 < r) {a : Fin h} {P : LineData d} {Q : LineData f} (hp : PairedPulse X Y a P Q) :
    logOffset (lineShift (X a) P) = r * logOffset (lineShift (Y a) Q) := by
  obtain ⟨N,M,hn,lim,input⟩ := seq
  obtain ⟨L,H,hl,lim',output⟩ := k
  exact cross_log_equal hx hy hr hn lim input hl lim' output hp

end LieMemory
