import AcoAnswers
import AcoArc

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

open CatalystCenterPetz

variable {u v : ℝ} {p q : ℕ}

theorem catalytic_card (hu : 1 < u) (hv : 0 < v)
    (ht : Real.log v / Real.log u ∈ Set.Icc (1/3:ℝ) (2/3))
    (hq : 0 < q) (hc : p.Coprime q) (he : (p:ℝ)/q = Real.log v / Real.log u)
    {G : Type} [Fintype G] [DecidableEq G] (K : Bool → Sq G)
    (hk : ∀ i, IsQuantumState (K i))
    (hr : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
    (h : Exact (fun i => src u v i ⊗ₖ K i) (fun i => tgt u v i ⊗ₖ K i)) :
    q ≤ Fintype.card G :=
  (catalytic_least hu hv ht hq hc he).2
    (show CatalyticDim (src u v) (tgt u v) (Fintype.card G) from ⟨G,_,_,K,rfl,hk,hr,h⟩)

def CriticalData (u v : ℝ) : Prop :=
  Fintype.card Site = 8 ∧
  (∀ d r, IsFaithfulState (experiment u v d r) ∧
    diagonal (fun _ : Site => ((1/32400:ℝ):ℂ)) ≤ experiment u v d r ∧
    ∀ i j, ∃ a : ℚ, (a:ℂ) = (experiment u v d r) i j) ∧
  (∀ d, experiment u v d true * experiment u v d false ≠
        experiment u v d false * experiment u v d true) ∧
  asymptoticRateOf (plainBlocks (src u v) (tgt u v)) = 1

theorem rational_critical (h : (u,v) ∈ RatRegion) : CriticalData u v := by
  obtain ⟨a,b,c⟩ := omega_bounds h.1
  have hu := zero_lt_one.trans a
  have hv := zero_lt_one.trans b
  have l : u < 3 := h.1.2.1
  have m : v^3 < u^2 := h.1.2.2.2
  have k : v ≤ 3 := by
    by_contra! g
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) g.le 3]
  exact ⟨site_card, fun d r => ⟨experiment_faithful hu hv d r,
    experiment_floor ⟨a.le,l.le⟩ ⟨b.le,k⟩ d r,rational_entries hu hv h.2 d r⟩,
    row_conflict hu hv,rate_one a hv ⟨c.1.le,c.2.le⟩⟩

def LargeWitnesses (N : ℕ) (u v : ℝ) : Prop :=
  CriticalData u v ∧ AnyBlock u v ∧ AllLarge u v ∧ Cat u v ∧
  (∀ n, 0 < n → plainBlocks (src u v) (tgt u v) n n → N < n) ∧
  (∀ d, CatalyticDim (src u v) (tgt u v) d → N < d)

theorem large_witnesses_dense (N : ℕ) :
    Dense {z : RatRegion | LargeWitnesses N z.val.1 z.val.2} := by
  apply (large_denominator_density N).1.mono
  rintro ⟨⟨x,y⟩,h⟩ ⟨ha,p,q,hp,hpq,hq,hc,he⟩
  obtain ⟨a,b,c⟩ := omega_bounds h.1
  have hv := zero_lt_one.trans b
  have ht := Set.Ioo_subset_Icc_self c
  have hh := log_five_irrational (u := x) h.1.1 h.1.2.1 h.2.1
  have e : ¬ Irrational (Real.log y / Real.log x) := not_not.mpr ha
  obtain ⟨i,j,k⟩ := classification a hv ht
  refine ⟨rational_critical h,i.mpr e,j.mpr e,k.mpr e,?_,?_⟩
  · intro n hn hn'
    have := block_lower a hv ht hh (by omega : 0 < q) hc he.symm hn hn'
    omega
  · intro d hd
    exact hq.trans_le ((catalytic_least a hv ht (by omega) hc he.symm).2 hd)

theorem no_dimension_cap (N : ℕ) :
    ∃ u v, RatPoint (u,v) ∧ LargeWitnesses N u v := by
  let _ : Nonempty RatRegion := ⟨⟨_,region_exists⟩⟩
  obtain ⟨z,h⟩ := (large_witnesses_dense N).nonempty
  exact ⟨z.val.1,z.val.2,z.property.2,h⟩

end ArithmeticCriticalObstruction

