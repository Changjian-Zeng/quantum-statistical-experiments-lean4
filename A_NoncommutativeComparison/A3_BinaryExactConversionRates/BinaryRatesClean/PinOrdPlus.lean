import PinOrdLog

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter Topology
open JointGrid SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1600000

variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}

theorem pos_scalar_packet (hw : ClosedPowers w) (x : L → ℝ) :
    plusFactors (scalarInput x) = lineTest w (fun i => x i / w i) := by
  unfold plusFactors scalarInput packetOf lineTest shiftBy Packet.one
  congr 1
  funext i
  change CFC.sqrt ((exp (x i) • (1:Sq Unit))⁻¹) =
    exp (-w i * (x i / w i) / 2) • (1:Sq Unit)
  rw [plus_scalar_inv,neg_mul,mul_div_cancel₀ _ (hw i).2.2]

theorem pos_scalar [Fintype L] [DecidableEq L] (hw : ClosedPowers w) (r : ClosedReading w f)
    (x : L → ℝ) :
    f (plusFactors (scalarInput x)) = exp (∑ i, x i * posCoeff w (coeff w f) i) := by
  rw [pos_scalar_packet hw,axis_formula r]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [posCoeff]; ring

theorem pos_mono (r : ClosedReading w f) (hs : ∀ i, 0 < w i)
    {X Y : L → Sq D} (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (le : ∀ i, X i ≤ Y i) :
    f (plusFactors (packetOf X hx)) ≤ f (plusFactors (packetOf Y hy)) := by
  apply r.mono
  have cmp (i : L) : (CFC.sqrt (Y i)⁻¹)ᴴ * CFC.sqrt (Y i)⁻¹ ≤
      (CFC.sqrt (X i)⁻¹)ᴴ * CFC.sqrt (X i)⁻¹ := by
    rw [form_root_gram (hy i).inv,form_root_gram (hx i).inv]
    exact form_inv_le (hx i) (hy i) (le i)
  refine ⟨CPTPMap.id D, fun i => ?_⟩
  change Step (CPTPMap.id D) (CFC.sqrt (X i)⁻¹) (CFC.sqrt (Y i)⁻¹) (w i)
  constructor
  · intro _
    rw [CPTPMap.id_apply]
    exact form_inv_le (plus_gram_pos (form_sqrt_pos (hy i).inv)) (plus_gram_pos (form_sqrt_pos (hx i).inv)) (cmp i)
  intro hu
  apply (JointLift.test_iff hu).mpr
  intro I fi di T ht
  rw [amp_id]
  exact ⟨fun _ => statistic_le_gram (cmp i) hu ht,
    fun hn => ((hs i).not_ge hn.le).elim⟩

theorem pos_ordinary [Fintype L] [DecidableEq L] (hw : ClosedPowers w)
    (r : ClosedReading w f) (hs : ∀ i, 0 < w i) (hp : ∀ i, 0 < coeff w f i) :
    Ordinary (posCoeff w (coeff w f)) (fun X => f (plusFactors X)) ∧
    PosDegree w (posCoeff w (coeff w f)) := by
  have d : PosDegree w (posCoeff w (coeff w f)) := by
    refine ⟨hs,fun i => div_pos (hp i) (hs i),?_⟩
    rw [← axis_sum r]
    exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (hs i).ne'
  refine ⟨⟨fun i => (d.2.1 i).le,(pos_degree_parts d).1,
    ?_,?_,?_,pos_scalar hw r,?_,?_⟩,d⟩
  · intro X h
    exact r.pos _ h
  · intro X Y
    rw [plus_sum,r.add]
  · intro X Y
    rw [plus_prod,r.mul]
  · intro X Y U hu hv h
    exact r.unitary (X := plusFactors X) (Y := plusFactors Y) U hu hv (plus_intertwine X Y U hu hv h)
  · intro E fe de X Y hx hy h
    exact pos_mono r hs hx hy h

end PinOrd
#print axioms PinOrd.pos_scalar_packet
#print axioms PinOrd.pos_scalar
#print axioms PinOrd.pos_mono
#print axioms PinOrd.pos_ordinary
