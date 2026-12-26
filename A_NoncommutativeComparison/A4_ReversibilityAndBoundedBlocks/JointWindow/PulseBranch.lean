import PulseAnalytic
import PulsePoisson

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker Topology

section
open scoped Matrix.Norms.Frobenius
variable {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
    {Φ : CPTPMap ι ο}

def pulsePair (G H : Fin Φ.krausLen → Matrix ο ι ℂ) :=
  ∑ j, (G j * (H j)ᴴ).trace

theorem pulse_pair_self (G : Fin Φ.krausLen → Matrix ο ι ℂ) :
    (pulsePair (Φ := Φ) G G).re = branchEnergy Φ G := by
  simp only [pulsePair,Complex.re_sum,branchEnergy,square_trace]

theorem pulse_pair_bound (G H : Fin Φ.krausLen → Matrix ο ι ℂ) (h : branchEnergy Φ G ≤ 1) :
    (2 * pulsePair (Φ := Φ) G H + (-(branchEnergy Φ H) : ℂ)).re ≤ 1 := by
  have hh : 0 ≤ ∑ j, ‖G j - H j‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  simp only [difference_square,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hh
  simp only [two_mul,pulsePair,Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.re_sum,
    branchEnergy,← square_trace] at h ⊢
  linarith only [hh,h]

theorem pulse_pair_entries {u : ℝ}
    {G : ℂ → Fin Φ.krausLen → Matrix ο ι ℂ} {V : Fin Φ.krausLen → Matrix ο ι ℂ}
    (h : ∀ j, PulseEntries u (fun z => G z j) (V j))
    (H : Fin Φ.krausLen → Matrix ο ι ℂ) :
    PulseEntry u (fun z => pulsePair (Φ := Φ) (G z) H) (pulsePair (Φ := Φ) V H) := by
  exact PulseEntry.sum (f := fun j z => (G z j * (H j)ᴴ).trace)
    (a := fun j => (V j * (H j)ᴴ).trace)
    fun j => ((h j).mul (PulseEntries.const u (H j)ᴴ)).tr

theorem pulse_scalar_comparison {G : ℂ → ℂ}
    (hl : ∀ t : ℝ, (G (Complex.I*t)).re ≤ 1)
    (hr : ∀ᵐ u : ℝ, ∃ V : ℂ, V.re ≤ 1 ∧ PulseEntry u G V) :
    (∀ x : ℝ, 0 < x → 2*x ≤ 1 → (G (x:ℂ)).re ≤ 1) ∧
    LeftComparison (fun t : ℝ => 1 - (G (Complex.I*t)).re)
      (fun x : ℝ => 1 - (G (x:ℂ)).re) := by
  obtain ⟨u,V,_,h⟩ := hr.exists
  refine half_comparison (fun z a b => h.analytic z (by rwa [abs_of_pos a])) h.bounded
    (fun t => ⟨(h.analytic _ (by simp)).continuousAt,hl t⟩) ?_
  filter_upwards [hr] with v hv
  obtain ⟨W,hw,hW⟩ := hv
  exact ⟨W,hw,hW.limit⟩

theorem pulse_energy {G : ℂ → Fin Φ.krausLen → Matrix ο ι ℂ}
    (hl : ∀ t : ℝ, branchEnergy Φ (G (Complex.I*t)) = 1)
    (hr : ∀ᵐ u : ℝ, ∃ V, branchEnergy Φ V ≤ 1 ∧
      ∀ j, PulseEntries u (fun z => G z j) (V j))
    {x : ℝ} (hx : 0 < x) (hx' : 2*x ≤ 1) : branchEnergy Φ (G x) ≤ 1 := by
  let H := G x
  let B := fun z => 2 * pulsePair (Φ := Φ) (G z) H + (-(branchEnergy Φ H) : ℂ)
  have hB : ∀ᵐ u : ℝ, ∃ V : ℂ, V.re ≤ 1 ∧ PulseEntry u B V := by
    filter_upwards [hr] with u hu
    obtain ⟨V,hV,p⟩ := hu
    exact ⟨_,pulse_pair_bound V H hV,((PulseEntry.const u 2).mul
      (pulse_pair_entries (Φ := Φ) (G := G) p H)).add (PulseEntry.const u _)⟩
  have h := (pulse_scalar_comparison (G := B)
    (fun t => pulse_pair_bound _ H (hl t).le) hB).1 x hx hx'
  dsimp only [B,H] at h
  rw [two_mul,Complex.add_re,Complex.add_re,Complex.neg_re,Complex.ofReal_re,pulse_pair_self] at h
  linarith only [h]

end

section
open scoped Matrix.Norms.L2Operator
variable {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
    {Φ : CPTPMap ι ο}

theorem pulse_origin_comparison {G : ℂ → Fin Φ.krausLen → Matrix ο ι ℂ}
    {R : Matrix ι ι ℂ} (hR : IsFaithfulState R)
    (hl : ∀ t : ℝ, branchEnergy Φ (G (Complex.I*t)) = 1)
    (hr : ∀ᵐ u : ℝ, ∃ V, branchEnergy Φ V ≤ 1 ∧
      ∀ j, PulseEntries u (fun z => G z j) (V j)) :
    LeftComparison (fun t : ℝ => 1 - originPair Φ (CFC.sqrt R) (G (Complex.I*t)))
      (fun x : ℝ => 1 - originPair Φ (CFC.sqrt R) (G x)) := by
  let H := fun j => Φ.kraus j * CFC.sqrt R
  let B := fun z => pulsePair (Φ := Φ) (G z) H
  have he (V : Fin Φ.krausLen → Matrix ο ι ℂ) :
      originPair Φ (CFC.sqrt R) V = (pulsePair (Φ := Φ) V H).re := by
    simp only [pulsePair,Complex.re_sum,originPair,H]
  have hB : ∀ᵐ u : ℝ, ∃ V : ℂ, V.re ≤ 1 ∧ PulseEntry u B V := by
    filter_upwards [hr] with u hu
    obtain ⟨V,hV,p⟩ := hu
    exact ⟨_,(he V).symm.trans_le (branch_pair_le_one hR hV),
      pulse_pair_entries (Φ := Φ) (G := G) p H⟩
  simp_rw [he]
  exact (pulse_scalar_comparison (G := B)
    (fun t => (he _).symm.trans_le (branch_pair_le_one hR (hl t).le)) hB).2

variable {d b n m e : ℕ} {ρ : Space d} {ω : Space b}
    (Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b))
    (P : Coordinates (2*e) → LineData d) (Q : Coordinates (2*e) → LineData b)
    {X : Space d} {A : Space b} (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω)
    (y : Coordinates (2*e)) (hr : rimOrder Φ X A (P y) (Q y))

include hρ hω hr in
theorem pulse_contract
    (T : Matrix (Word d m × Fin b) (Word d m × Fin b) ℂ) (hT : IsFaithfulState T) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), branchEnergy Φ (branchVector Φ (jointState n ρ ω) T
      (realProduct m (anchorField (anchor X) P) (anchorField (anchor A) Q) y)
      (realProduct n (anchorField (anchor X) P) (anchorField (anchor A) Q) y) x) ≤ 1 := by
  let R := jointState n ρ ω
  have hR : IsFaithfulState R := tensor_reference hρ hω
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with x hx h
  have hx' : 2*x ≤ 1 := by linarith
  have he := pulse_energy (G := pulseBranch Φ X A (P y) (Q y) R T)
    (pulse_branch_left Φ X A (P y) (Q y) R T hR)
    (pulse_branch_entries Φ X A (P y) (Q y) R T hT hr) hx hx'
  rw [pulse_branch_real _ _ _ _ _ _ _ hx hx'] at he
  exact he

include hρ hω hr in
theorem pulse_compare :
    LeftComparison (fun t => 1 - originPair Φ (CFC.sqrt (jointState n ρ ω))
      (fun j => (axisOutput m (anchorField (anchor X) P) (anchorField (anchor A) Q) ρ ω (t,y))ᴴ *
        Φ.kraus j * axisInput n (anchorField (anchor X) P) (anchorField (anchor A) Q) ρ ω (t,y)))
      (stripLoss Φ (jointState n ρ ω) (jointState m ρ ω)
        (realProduct m (anchorField (anchor X) P) (anchorField (anchor A) Q) y)
        (realProduct n (anchorField (anchor X) P) (anchorField (anchor A) Q) y)) := by
  let R := jointState n ρ ω
  let T := jointState m ρ ω
  have hR : IsFaithfulState R := tensor_reference hρ hω
  have hT : IsFaithfulState T := tensor_reference hρ hω
  intro x hx hx'
  have he := pulse_origin_comparison (G := pulseBranch Φ X A (P y) (Q y) R T) hR
    (pulse_branch_left Φ X A (P y) (Q y) R T hR)
    (pulse_branch_entries Φ X A (P y) (Q y) R T hT hr) x hx hx'
  dsimp only at he
  rw [pulse_branch_real _ _ _ _ _ _ _ hx hx'] at he
  simp_rw [pulse_branch_axis] at he
  exact he

end
end LieMemory
