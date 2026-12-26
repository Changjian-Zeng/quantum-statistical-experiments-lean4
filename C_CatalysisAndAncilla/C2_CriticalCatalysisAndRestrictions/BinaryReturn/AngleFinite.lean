import AngleCap
import AngleStrict

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

open Set
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s C : ℝ}

variable {M : ℝ}

structure Anchor (X Y : Matrix I I ℂ) (S T : Matrix O O ℂ) (s C M : ℝ) where
  atPoint : Disk → Trial X Y S T
  source : ∀ x, (atPoint x).src = x
  dest : ∀ x r, (atPoint x).dst r = 1
  control : ∀ x (F : Signal O), 0 ≤ F → 0 ≤ flow s C (atPoint x) F →
    mass x F ≤ M * mass 1 F

theorem Anchor.controls (a : Anchor X Y S T s C M) : Controls X Y S T s C M :=
  fun F p h x => a.control x F p (h _)

def lives (σ : Finset Disk) (u : Trial X Y S T) := u.src ∈ σ ∧ ∀ r, u.dst r ∈ σ

def total (σ : Finset Disk) : Signal O →L[ℝ] ℝ := ∑ x ∈ σ, mass x

theorem total_apply (σ : Finset Disk) (F : Signal O) : total σ F = ∑ x ∈ σ, mass x F := by
  rw [total,ContinuousLinearMap.sum_apply]

theorem flow_congr {u : Trial X Y S T} {σ : Finset Disk} (h : lives σ u)
    {F G : Signal O} (k : ∀ x ∈ σ, F x = G x) : flow s C u F = flow s C u G := by
  rw [flow_apply,flow_apply,mass_apply,mass_apply,k _ h.1]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by rw [k _ (h.2 r)]

theorem bounded_rejection (emp : ¬ (sectionSet X Y S T s C).Nonempty) (M : ℝ) :
    ∃ Q : Finset (Trial X Y S T), ∀ F ∈ cap (mass 1) M, ¬ ∀ u ∈ Q, 0 ≤ flow s C u F := by
  by_contra! h
  let A := fun u : Trial X Y S T => {F | 0 ≤ flow s C u F}
  have c (u) : IsClosed (A u) := isClosed_le continuous_const (flow s C u).continuous
  have f (q : Finset _) : (cap (mass 1) M ∩ ⋂ u ∈ q, A u).Nonempty := by
    obtain ⟨F,p,hF⟩ := h q
    exact ⟨F,p,mem_iInter₂.mpr hF⟩
  obtain ⟨F,p,v⟩ := (cap_compact (mass 1) M).inter_iInter_nonempty A c f
  exact emp ⟨F,p.1,p.2.1,fun u => mem_iInter.mp v u⟩

theorem reduction (a : Anchor X Y S T s C M) (emp : ¬ (sectionSet X Y S T s C).Nonempty) :
    ∃ (σ : Finset Disk) (L : Finset (Trial X Y S T)), 1 ∈ σ ∧ (∀ u ∈ L, lives σ u) ∧
      ∀ F ∈ cap (total σ) 1, ¬ ∀ u ∈ L, 0 ≤ flow s C u F := by
  classical
  obtain ⟨Q,q⟩ := bounded_rejection emp M
  let σ : Finset Disk := insert 1 (Q.biUnion fun u =>
    insert u.src (Finset.univ.image u.dst))
  have one : 1 ∈ σ := Finset.mem_insert_self _ _
  have inside (u : Trial X Y S T) (p : u ∈ Q) : lives σ u :=
    ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u,p,Finset.mem_insert_self _ _⟩),
     fun r => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u,p,Finset.mem_insert_of_mem
       (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩)⟩
  refine ⟨σ,Q ∪ σ.image a.atPoint,one,?_,?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with h|h
    · exact inside u h
    obtain ⟨x,k,rfl⟩ := Finset.mem_image.mp h
    exact ⟨by rw [a.source]; exact k,fun r => by rw [a.dest]; exact one⟩
  intro F p g
  have t (x) (k : x ∈ σ) : mass x F ≤ M * mass 1 F :=
    a.control x F p.1 (g _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ k)))
  have u := p.2.1
  rw [total_apply] at u
  have pos : 0 < mass 1 F := by
    rcases (mass_pos p.1 1).eq_or_lt with z|w
    · have m : ∑ x ∈ σ, mass x F ≤ 0 := Finset.sum_nonpos fun x k =>
        (t x k).trans_eq (by rw [← z,mul_zero])
      rw [u] at m
      exact (one_pos.not_ge m).elim
    exact w
  let G : Signal O := fun x => if x ∈ σ then F x else 0
  have e (x) (k : x ∈ σ) : G x = F x := if_pos k
  have gp : 0 ≤ G := by
    intro x
    change (0 : Matrix O O ℂ × Matrix O O ℂ) ≤ if x ∈ σ then F x else 0
    split
    · exact p.1 x
    exact le_rfl
  have h : (mass 1 F)⁻¹ • G ∈ cap (mass 1) M := by
    refine ⟨smul_nonneg (inv_nonneg.mpr pos.le) gp,?_,fun x => ?_⟩
    · have v : mass 1 G = mass 1 F := by rw [mass_apply,mass_apply,e _ one]
      rw [map_smul,smul_eq_mul,v,inv_mul_cancel₀ pos.ne']
    rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ pos,mul_comm]
    by_cases k : x ∈ σ
    · have v : mass x G = mass x F := by rw [mass_apply,mass_apply,e x k]
      exact v.trans_le (t x k)
    have v : mass x G = 0 := by simp [mass_apply,G,k]
    exact v.trans_le (pos.le.trans (t _ one))
  apply q _ h
  intro i hi
  rw [map_smul,flow_congr (inside i hi) e]
  exact smul_nonneg (inv_nonneg.mpr pos.le) (g _ (Finset.mem_union_left _ hi))

theorem negative_sum (a : Anchor X Y S T s C M) (emp : ¬ (sectionSet X Y S T s C).Nonempty) :
    ∃ (σ : Finset Disk) (n : ℕ) (u : Fin n → Trial X Y S T) (w : Fin n → ℝ), 1 ∈ σ ∧
      (∀ i, lives σ (u i)) ∧ (∀ i, 0 ≤ w i) ∧
      ∀ F ∈ cap (total σ) 1, (∑ i, w i * flow s C (u i) F) < 0 := by
  obtain ⟨σ,L,one,v,g⟩ := reduction a emp
  let e := (Fintype.equivFin L).symm
  let u := fun i => (e i).val
  have h (F) (p : F ∈ cap (total σ) 1) : ¬ ∀ i, 0 ≤ flow s C (u i) F := by
    intro b
    apply g F p
    intro t k
    obtain ⟨i,x⟩ := e.surjective ⟨t,k⟩
    exact (show u i = t from congrArg Subtype.val x) ▸ b i
  obtain ⟨w,p,j⟩ := strict_sum (cap_compact _ _) (cap_convex _ _) (fun i => flow s C (u i)) h
  exact ⟨σ,_,u,w,one,fun i => v _ (e i).property,p,j⟩

end AngleExtension
