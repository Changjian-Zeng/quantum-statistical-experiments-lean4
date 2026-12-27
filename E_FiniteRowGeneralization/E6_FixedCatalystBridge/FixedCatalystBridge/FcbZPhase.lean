import FcbZRows
import FcbZNumber
import FcbZRates
import FcbPPhase

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure CatalystCenterPetz

theorem phase_data_state (ζ : ℂ) (hz : ‖ζ‖ = 1) (i : Fin 3) :
    IsQuantumState (phaseExperiment (Real.sqrt (1/2) : ℂ) ζ i) :=
  ray_state (phaseRows_unit ζ hz i)

def PhaseTable (ζ : ℂ) (accept : ℕ → Prop) : Prop :=
  let X := phaseExperiment (Real.sqrt (1/2) : ℂ) 1
  let Y := phaseExperiment (Real.sqrt (1/2) : ℂ) ζ
  (∀ i, IsQuantumState (Y i)) ∧
  asymptoticRateOf (plainBlocks X Y) = 1 ∧
  asymptoticRateOf (commonCatalyticBlocks X Y) = 1 ∧
  asymptoticRateOf (preparedBlocks X Y) = 1 ∧
  (∀ n m, preparedBlocks X Y n m ↔ m ≤ n) ∧
  (∀ n m, plainBlocks X Y n m ↔ m < n ∨ m = n ∧ accept n) ∧
  (∀ n m, commonCatalyticBlocks X Y n m ↔ m < n ∨ m = n ∧ accept n)

theorem concrete_phase_classification (ζ : ℂ) (hz : ‖ζ‖ = 1) :
    PhaseTable ζ (fun n => ζ ^ n = 1) := by
  obtain ⟨hp,ho,hc,hr⟩ := phase_classification
    (phaseRows_unit 1 norm_one) (phaseRows_unit ζ hz)
    (phaseRows_01 1) (phaseRows_02 1) (phaseRows_12 1)
    (phaseRows_01 ζ) (phaseRows_02 ζ) (phaseRows_12 ζ) hz
  have hx := phase_data_state 1 norm_one
  have hy := phase_data_state ζ hz
  exact ⟨hy,hr,(common_rate_eq_plain hx hy).trans hr,
    (prepared_blocks_rate hx hy).trans hr,hp,ho,hc⟩

def RationalPhaseTable (ζ : ℂ) (accept : ℕ → Prop) : Prop :=
  (∀ i j k, ∃ a b : ℚ, (phaseExperiment (Real.sqrt (1/2) : ℂ) ζ i j k).re = a ∧
      (phaseExperiment (Real.sqrt (1/2) : ℂ) ζ i j k).im = b) ∧
    PhaseTable ζ accept

theorem rational_phase_table (ζ : ℂ) (hz : ‖ζ‖ = 1)
    (hq : ∃ a b : ℚ, ζ.re = a ∧ ζ.im = b)
    {accept : ℕ → Prop} (he : ∀ n : ℕ, ζ ^ n = 1 ↔ accept n) :
    RationalPhaseTable ζ accept := by
  refine ⟨phaseRows_rat ζ hq,?_⟩
  rw [show accept = (fun n => ζ ^ n = 1) by
    exact funext (fun n => propext (he n).symm)]
  exact concrete_phase_classification ζ hz

theorem uniform_phase_register :
    ∃ p : Fin 3 → Fin 3 × Fin 3 → ℝ, PairLaw p (1/4) ∧
      (∀ i, IsQuantumState (diagLaw (p i))) ∧
      Exact (fun i => tensorPowerMat (phaseExperiment (Real.sqrt (1/2) : ℂ) 1 i) 1) (fun i => diagLaw (p i)) ∧
      ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ n m,
        fixedBlocks (phaseExperiment (Real.sqrt (1/2) : ℂ) 1) (phaseExperiment (Real.sqrt (1/2) : ℂ) ζ) (fun i => diagLaw (p i)) n m
          ↔ m ≤ n := by
  have hx := phaseRows_unit 1 norm_one
  have h (ζ : ℂ) (hz : ‖ζ‖ = 1) :=
    phase_norm (phaseRows_01 ζ) (phaseRows_02 ζ) (phaseRows_12 ζ) hz
  obtain ⟨p,hp⟩ := pair_law_many (T := Fin 3) (s := 1/4) (by norm_num) (by norm_num)
  have ha (i) := diagonal_state _ (hp.2.1 i) (hp.2.2.1 i)
  have he := tag_prepare (c := 1) hp hx (fun i j hne => by
    rw [h 1 norm_one i j hne]
    norm_num)
  refine ⟨p,hp,ha,he,fun ζ hz n m => ⟨fun e => ?_,fun le => ?_⟩⟩
  · have law := (concrete_phase_classification ζ hz).2.2.2.2.1
    exact (law n m).mp ⟨_,_,_,_,ha,⟨1,one_pos,he⟩,e⟩
  exact tag_fixed hp hx (phase_data_state ζ hz)
    ((phase_test hx (phaseRows_unit ζ hz) (h 1 norm_one) (h ζ hz) n m).mpr le)

theorem three_phase_pure_separation :
    RationalPhaseTable 1 (fun _ => True) ∧
    RationalPhaseTable (-1) Even ∧
    RationalPhaseTable phaseThird (fun n => n = 0) ∧
    (∀ n : ℕ, 0 < n → phaseThird ^ n ≠ 1) := by
  refine ⟨rational_phase_table 1 norm_one ⟨1,0,by simp⟩ (fun n => by simp),
    rational_phase_table (-1) (by simp) ⟨-1,0,by simp⟩
      (fun _ => neg_one_pow_eq_one_iff_even (by norm_num)),
    rational_phase_table phaseThird phaseThird_norm phaseThird_rat ?_,phaseThird_not_root⟩
  intro n
  constructor
  · exact fun h => Nat.eq_zero_of_not_pos (fun hn => phaseThird_not_root n hn h)
  · rintro rfl
    exact pow_zero _

end FixedCatalystBridge
