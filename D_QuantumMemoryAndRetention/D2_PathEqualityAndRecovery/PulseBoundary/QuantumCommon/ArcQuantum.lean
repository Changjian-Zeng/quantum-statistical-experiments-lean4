import QuantumCommon.ArcCertificate

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

theorem arc_quantum (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    ∃ p q x y u v ℓ a b r : ℝ, 0 < p ∧ p < 1/2 ∧ 0 < q ∧ q < 1/2 ∧
    0 < x ∧ 0 < y ∧ x^2+y^2=1 ∧ arcBasis X Y p q x y ∧
    arcTie p q x y u v ℓ a b r ∧ arcRadius X Y = bandLevel p q y a b r ℓ ∧
    (∃ Z, arcCenter X Y Z a b (arcRadius X Y)) := by
  obtain ⟨W,p,q,x,y,hw,hp,hp',hq,hq',hx₀,hy₀,hc,h₁,h₂⟩ :=
    spin_pair_interior X Y hx hy hX hY hne
  obtain ⟨u,v,ℓ,hℓ,ht⟩ := arc_witness hp hp' hq hq' hx₀ hy₀ hc
  obtain ⟨a,b,r,ha,hb,hr,hr',hd,he,hf⟩ := band_levels hp hp' hq hq' hx₀ hy₀ hc hℓ
  have h := ht a b r ha hb hr hr' hd he hf
  have hy' : Y = arcRotate W x y q := by
    rw [h₂,arcRotate,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hz : arcCenter X Y (arcRotate W v u r) a b (bandLevel p q y a b r ℓ) := by
    rw [h₁,hy']
    exact arc_center hw hp hp' hq hq' hc h
  have HL := (arc_radius hz).1
  refine ⟨p,q,x,y,u,v,ℓ,a,b,r,hp,hp',hq,hq',hx₀,hy₀,hc,⟨W,hw,h₁,h₂⟩,h,HL,?_⟩
  rw [HL]
  exact ⟨_,hz⟩

theorem arc_quantum_unique (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (hX : X.PosDef) (hY : Y.PosDef) (hne : X * Y ≠ Y * X) :
    0 < arcRadius X Y ∧
    ∃! Z : Matrix (Fin 2) (Fin 2) ℂ, IsQuantumState Z ∧ arcMax X Y Z = arcRadius X Y := by
  obtain ⟨_,_,_,_,_,_,_,a,b,_,_,_,_,_,_,_,_,_,_,_,Z,hz⟩ :=
    arc_quantum X Y hx hy hX hY hne
  have hZ := hz.2.2.2.1
  have h := (arc_radius hz).2
  exact ⟨hz.2.2.1,Z,⟨hZ,(h Z hZ).2.mpr rfl⟩,fun T hT => (h T hT.1).2.mp hT.2⟩

end QuantumCommon
