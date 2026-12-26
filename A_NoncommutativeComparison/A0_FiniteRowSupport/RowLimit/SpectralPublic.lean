import SpectralDomain

noncomputable section
namespace ListSpectrum
open QuantumCommon RowLists
open scoped Classical ENNReal
set_option maxHeartbeats 1600000
variable {T : Type} {X : Table T}

def extendTest (f : Tests (origin (point X))) (Y : Table T) : ℝ :=
  if h : point Y ∈ cone (point X) then f.val ⟨point Y,h⟩ else 0

variable [Fintype T] (hx : shared X)
include hx

theorem extend_normalized (f : Tests (origin (point X))) : Normalized X (extendTest f) := by
  have eq (Y : Table T) (hy : Y ∈ domain X) :
      extendTest f Y = f.val ⟨point Y,(domain_iff hx).mp hy⟩ :=
    by rw [extendTest,dite_eq_left ((domain_iff hx).mp hy)]
  refine ⟨(eq X (domain_origin hx)).trans f.property.2.1,?_,?_,?_⟩
  · intro Y hy
    rw [eq Y hy]
    exact f.property.1.pos _
  · intro Y hy Z hz h
    rw [eq Y hy,eq Z hz]
    exact f.property.1.mono (show point Y ≤ point Z from h)
  intro Y hy Z hz
  rw [eq _ (domain_tensor hx hy hz),eq Y hy,eq Z hz]
  exact f.property.2.2 ⟨point Y,(domain_iff hx).mp hy⟩ ⟨point Z,(domain_iff hx).mp hz⟩

theorem spectrum_eq {Y : Table T} (hy : Y ∈ domain X) :
    sSup (ENNReal.ofReal '' values X Y) =
      envelope (origin (point X)) ⟨point Y,(domain_iff hx).mp hy⟩ := by
  apply le_antisymm
  · rw [maximum (cone_base _) (dominates _)]
    refine sSup_le ?_
    rintro _ ⟨a,ha,rfl⟩
    exact ENNReal.ofReal_le_ofReal (value_le hx hy ha)
  refine iSup_le fun f => le_sSup (Set.mem_image_of_mem ENNReal.ofReal ?_)
  refine ⟨hy,extendTest f,extend_normalized hx f,?_⟩
  rw [extendTest,dite_eq_left ((domain_iff hx).mp hy)]

theorem maximum_value {Y : Table T} (hy : Y ∈ domain X) (hn : ¬ constant Y) :
    ∃ a : ℝ, 0 < a ∧ IsGreatest (values X Y) a ∧ testRate X Y = (ENNReal.ofReal a)⁻¹ := by
  have mem := (domain_iff hx).mp hy
  have hpos := height_strict hx hy.2 hn mem
  obtain ⟨f,hf⟩ := attain (cone_base _) (dominates _) hpos
  refine ⟨_,hpos,⟨⟨hy,extendTest f,extend_normalized hx f,?_⟩,fun _ ha => value_le hx hy ha⟩,?_⟩
  · rw [extendTest,dite_eq_left mem,hf]
  rw [testRate,ite_eq_left hy,spectrum_eq hx hy,maximum (cone_base _) (dominates _)]

theorem table_rate (Y : Table T) : capacity (point X) (point Y) = testRate X Y := by
  unfold testRate
  split
  next hy => rw [spectrum_eq hx hy,inside_inverse ((domain_iff hx).mp hy)]
  next hy => exact outside_zero fun h => hy ((domain_iff hx).mpr h)

theorem equal_output {Y : Table T} (hy : Y ∈ domain X) (hn : constant Y) :
    testRate X Y = ∞ := by
  rw [← table_rate hx Y]
  exact zero_top base (constant_zero hy.2 hn)

end ListSpectrum

#print axioms ListSpectrum.extendTest
#print axioms ListSpectrum.extend_normalized
#print axioms ListSpectrum.spectrum_eq
#print axioms ListSpectrum.maximum_value
#print axioms ListSpectrum.table_rate
#print axioms ListSpectrum.equal_output
