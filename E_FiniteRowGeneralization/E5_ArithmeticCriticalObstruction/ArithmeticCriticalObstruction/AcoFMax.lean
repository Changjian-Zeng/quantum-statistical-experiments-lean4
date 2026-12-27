import AcoFPath
import AcoFHeight

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker


theorem f_max {J : Type} [Fintype J] [Nonempty J] (S : Sq J)
    (hS : ∀ i, S i i ≠ 0) (W : J → ℝ) :
    ∃ g : ℝ, (∃ i j, S i j ≠ 0 ∧ W j-W i = g) ∧
      (∀ i j, S i j ≠ 0 → W j-W i ≤ g) := by
  classical
  let T := univ.filter (fun z : J × J => S z.1 z.2 ≠ 0)
  obtain ⟨i⟩ := ‹Nonempty J›
  have hn : T.Nonempty := ⟨(i,i),mem_filter.mpr ⟨mem_univ _,hS i⟩⟩
  obtain ⟨⟨x,y⟩,hxy,h⟩ := Finset.exists_max_image T (fun z => W z.2-W z.1) hn
  refine ⟨_,⟨x,y,(mem_filter.mp hxy).2,rfl⟩,fun a b hab => ?_⟩
  exact h (a,b) (mem_filter.mpr ⟨mem_univ _,hab⟩)

theorem f_aux {J : Type} [Fintype J] [Nonempty J] (S : Sq J)
    (hS : ∀ i, S i i ≠ 0) (W : J → ℝ) (t H : ℝ) (hH : 0 < H)
    (h : ∀ i j, S i j ≠ 0 →
      ∃ (x y : Site) (a b : J), (basic false) x y ≠ 0 ∧ S a b ≠ 0 ∧
        t+W i = pos t x.1 + (if x.2 then H else 0)+W a ∧
        t+H+W j = pos t y.1 + (if y.2 then H else 0)+W b) :
    ∃ p q : ℕ, 0 < q ∧ p.Coprime q ∧ (p:ℝ)/q = t ∧ q ≤ Fintype.card J := by
  classical
  obtain ⟨g,⟨i,j,hij,hg⟩,hmax⟩ := f_max S hS W
  let T := {a : J // ∃ b, S a b ≠ 0 ∧ W b-W a = g}
  let n : Nonempty T := ⟨⟨i,j,hij,hg⟩⟩
  have hstep (z : T) :
      ∃ u : T, W u.val-W z.val = t ∨ W u.val-W z.val = t-1 ∨ W u.val-W z.val = -1 := by
    obtain ⟨w,hw,he⟩ := z.property
    obtain ⟨x,y,a,b,hb,hs,h₁,h₂⟩ := h z.val w hw
    obtain ⟨ha,hu⟩ := f_height hH hb ((hmax a b hs).trans he.ge) h₁ h₂
    exact ⟨⟨a,b,hs,ha.trans he⟩,hu⟩
  obtain ⟨p,q,hq,hc,ht,hd⟩ := f_rational (fun z : T => W z.val) t hstep
  exact ⟨p,q,hq,hc,ht,hd.trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)⟩

end ArithmeticCriticalObstruction
