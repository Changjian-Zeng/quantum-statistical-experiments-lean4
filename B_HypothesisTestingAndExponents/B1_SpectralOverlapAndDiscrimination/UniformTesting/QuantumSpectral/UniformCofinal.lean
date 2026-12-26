import QuantumSpectral.UniformRoots
import QuantumSpectral.UniformMinimum
import QuantumSpectral.OrderNet

/-! Loewner-cofinal subfamilies. Equal-trace labels are a separate case:
a domination certificate there can only witness equality. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {S R U V : Set (Space m)}

theorem cofinal_equal_trace (us : U ⊆ S)
    (co : ∀ X ∈ S, ∃ A ∈ U, X ≤ A)
    (eq : ∀ X ∈ S, ∀ A ∈ S, X.trace = A.trace) : U = S := by
  refine Set.Subset.antisymm us fun X hX => ?_
  obtain ⟨A,hA,h⟩ := co X hX
  have k : A - X = 0 := (Matrix.le_iff.mp h).trace_eq_zero_iff.mp
    (by rw [trace_sub,eq X hX A (us hA),sub_self])
  rwa [← sub_eq_zero.mp k]

theorem risk_tensor_mono {X Y A B : Space m} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (l : X ≤ A) (h : Y ≤ B) (d r : ℝ) {n : ℕ} {E : Space (m^n)} (he : Eff E) :
    risk ((scale d n : ℂ) • matTensorPow X n) ((scale r n : ℂ) • matTensorPow Y n) E ≤
      risk ((scale d n : ℂ) • matTensorPow A n) ((scale r n : ℂ) • matTensorPow B n) E := by
  simp only [risk,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  have p := trace_mono he.2 (tensor_monotone hx l n)
  have q := trace_mono he.1 (tensor_monotone hy h n)
  rw [trace_mul_comm,trace_mul_comm (1-E)] at p
  rw [trace_mul_comm,trace_mul_comm E] at q
  exact add_le_add (mul_le_mul_of_nonneg_left p (scale_pos d n).le)
    (mul_le_mul_of_nonneg_left q (scale_pos r n).le)

variable (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
    (us : U ⊆ S) (vr : V ⊆ R)
    (cs : ∀ X ∈ S, ∃ A ∈ U, X ≤ A)
    (cr : ∀ Y ∈ R, ∃ B ∈ V, Y ≤ B)
include hs hr us vr cs cr

theorem allows_cofinal (d r : ℝ) (n : ℕ) (c : ℝ) :
    Allows (blockRows S d n) (blockRows R r n) c ↔
      Allows (blockRows U d n) (blockRows V r n) c := by
  constructor
  · rintro ⟨E,he,h⟩
    exact ⟨E,he,fun X hX Y hY => h X (image_mono us hX) Y (image_mono vr hY)⟩
  rintro ⟨E,he,h⟩
  refine ⟨E,he,?_⟩
  rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩
  obtain ⟨A,hA,l⟩ := cs X hX
  obtain ⟨B,hB,k⟩ := cr Y hY
  exact (risk_tensor_mono (hs X hX) (hr Y hY) l k d r he).trans
    (h _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩)

theorem blockLoss_cofinal (d r : ℝ) (n : ℕ) :
    blockLoss S R d r n = blockLoss U V d r n := by
  unfold blockLoss loss
  exact congrArg sInf (Set.ext fun c => allows_cofinal hs hr us vr cs cr d r n c)

theorem cofinal_hardest (ku : IsCompact U) (kv : IsCompact V)
    (nu : U.Nonempty) (nv : V.Nonempty)
    (au : ∀ X ∈ U, ∀ Y ∈ U, X * Y = Y * X)
    (av : ∀ X ∈ V, ∀ Y ∈ V, X * Y = Y * X) (d r : ℝ) :
    ∃ X ∈ U, ∃ Y ∈ V, ∃ v : ℝ,
      Tendsto (fun n : ℕ => (blockLoss {X} {Y} d r n)^(1/(n:ℝ))) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop (𝓝 v) ∧
      ∀ n : ℕ, 0 < n → blockLoss S R d r n ≤ 32 * ((n:ℝ)+1)^(2*m) * v^n := by
  obtain ⟨x,y,v,p,q,h⟩ := uniform_hardest ku kv nu nv
    (fun X hX => hs X (us hX)) (fun Y hY => hr Y (vr hY)) au av d r
  simp only [blockLoss_cofinal hs hr us vr cs cr d r]
  exact ⟨x.val,x.property,y.val,y.property,v,p,q,h⟩

end QuantumSpectral

namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology
variable {m : ℕ} {I J : Type} [Nonempty I] [Nonempty J]
    {X : I → Space m} {Y : J → Space m} {U V : Set (Space m)}
    (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
    (us : U ⊆ range X) (vr : V ⊆ range Y)
    (cs : ∀ i, ∃ A ∈ U, X i ≤ A)
    (cr : ∀ j, ∃ B ∈ V, Y j ≤ B)
    (ku : IsCompact U) (kv : IsCompact V)
include kx ky hx hy us vr cs cr ku kv

theorem compactRate_cofinal (o : Bool) (r : ℝ)
    [Nonempty U] [Nonempty V] :
    compactRate X Y o r = compactRate (fun x : U => x.val) (fun y : V => y.val) o r := by
  have s := forall_mem_range.mpr hx
  have t := forall_mem_range.mpr hy
  have p : IsCompact (range fun x : U => x.val) := by simpa
  have q : IsCompact (range fun y : V => y.val) := by simpa
  apply cuts_equal
  intro d
  have l := operational_roots_psd kx ky hx hy d r
  have h := operational_roots_psd p q (fun x => s _ (us x.property)) (fun y => t _ (vr y.property)) d r
  simp only [blockLoss_cofinal s t us vr (forall_mem_range.mpr cs) (forall_mem_range.mpr cr) d r] at l
  simp only [Subtype.range_coe] at h
  cases o
  · exact l.1.trans h.1.symm
  · exact l.2.trans h.2.symm

theorem compact_cofinal_formula
    (au : ∀ A ∈ U, ∀ B ∈ U, A * B = B * A)
    (av : ∀ A ∈ V, ∀ B ∈ V, A * B = B * A)
    (o : Bool) (r : ℝ) :
    compactRate X Y o r = (⨅ i, ⨅ j, hoeffding (X i) (Y j) r) ∧
      ∃ i j, X i ∈ U ∧ Y j ∈ V ∧ compactRate X Y o r = hoeffding (X i) (Y j) r := by
  have nu : U.Nonempty := (cs (Classical.arbitrary I)).imp fun _ h => h.1
  have nv : V.Nonempty := (cr (Classical.arbitrary J)).imp fun _ h => h.1
  have := nu.to_subtype
  have := nv.to_subtype
  have s := forall_mem_range.mpr hx
  have t := forall_mem_range.mpr hy
  have p : IsCompact (range fun x : U => x.val) := by simpa
  have q : IsCompact (range fun y : V => y.val) := by simpa
  have hp (x : U) := s _ (us x.property)
  have hq (y : V) := t _ (vr y.property)
  obtain ⟨x,y,least⟩ := hoeffding_minimum p q hp hq r
  obtain ⟨i,hi⟩ := us x.property
  obtain ⟨j,hj⟩ := vr y.property
  have e : compactRate X Y o r = hoeffding (X i) (Y j) r := by
    rw [compactRate_cofinal kx ky hx hy us vr cs cr ku kv o r,
      compact_commuting_formula p q hp hq (fun a b => au _ a.property _ b.property)
        (fun a b => av _ a.property _ b.property),least,hi,hj]
  refine ⟨le_antisymm (compact_hoeffding_upper kx ky hx hy o r) ?_,
    i,j,hi.symm ▸ x.property,hj.symm ▸ y.property,e⟩
  exact ((iInf_le (fun a => ⨅ b, hoeffding (X a) (Y b) r) i).trans
    (iInf_le (fun b => hoeffding (X i) (Y b) r) j)).trans_eq e.symm

end QuantumSpectral

#print axioms QuantumSpectral.cofinal_equal_trace
#print axioms QuantumSpectral.risk_tensor_mono
#print axioms QuantumSpectral.allows_cofinal
#print axioms QuantumSpectral.blockLoss_cofinal
#print axioms QuantumSpectral.cofinal_hardest
#print axioms QuantumSpectral.compactRate_cofinal
#print axioms QuantumSpectral.compact_cofinal_formula
