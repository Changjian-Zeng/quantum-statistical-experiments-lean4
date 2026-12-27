import FpcDecode
import FpcScale

namespace LinearPreparation
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure CriticalBlockStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {T I : Type} [Fintype T] [Nonempty T] [Fintype I] [DecidableEq I]
    {X : T → Sq I}

/-- The bound only uses the logarithm of the comparison factor.
The auxiliary may have arbitrary finite dimension and may be singular. -/
theorem injective_preparation (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ {G : Type} [Fintype G] [DecidableEq G] {K : T → Sq G},
        (∀ i, IsQuantumState (K i)) → ∀ {c B : ℝ}, c ∈ dominationSet K → Real.logb 2 c ≤ B →
        Exact (fun i => tensorPowerMat (X i) ⌈a+b*B⌉₊) K := by
  classical
  obtain ⟨q,t,ht,hq,hs,hb,hm⟩ := signal_block hx hi
  obtain ⟨a,b,ha,hb',hl⟩ := linear_schedule (Fintype.card_pos (α := T)) ht
  refine ⟨a,b,ha,hb',?_⟩
  intro G _ _ K hk c B hc hB
  obtain ⟨l,hle,he,he'⟩ := hl c B hc.1 hB
  have hd := amplified_decode q hq hs hb hk hc.2 l he he'
  have hp := exact_trans (exact_power hm l) hd
  refine exact_trans (discard_power X (fun i => (hx i).2) hle) ?_
  obtain ⟨Φ,hΦ⟩ := hp
  refine ⟨relabel (flatWord I l t) (Equiv.refl G) Φ,fun i => ?_⟩
  dsimp only at hΦ ⊢
  rw [tensor_flatten,relabel_apply,hΦ]
  rfl

omit [Fintype T] [Nonempty T] in
theorem cost_controls_factor {G : Type} [Fintype G] {K : T → Sq G} {B C : ℝ}
    (h : AuxiliaryCost K C) (hb : C ≤ B) :
    ∃ c : ℝ, c ∈ dominationSet K ∧ Real.logb 2 c ≤ B := by
  obtain ⟨d,hd,_,c,hc,rfl⟩ := h
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨c,hc.1,(le_add_of_nonneg_left (Real.logb_nonneg (by norm_num) hd')).trans hb⟩

end LinearPreparation
