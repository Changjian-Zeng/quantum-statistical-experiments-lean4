import AcoLift
import AcoPRelation
import AcoVRoots
import AcoUGeneric

namespace ArithmeticCriticalObstruction
open Filter Topology Polynomial
variable {S : Set ℝ} {x : ℝ} {xs : ℕ → ℝ}

theorem enter_axis (hx : ¬ IsAlgebraic (Subring.closure S) x) (hl : Tendsto xs atTop (𝓝 x)) :
    Specializes S x xs ∅ := by
  let f := (Subring.closure S).subtype
  refine ⟨Polynomial (Subring.closure S),_,eval₂RingHom f x, fun n => eval₂RingHom f (xs n),
    ?_,⟨X,by simp,by simp⟩,by simp,?_,?_⟩
  · intro c hc
    let a : Subring.closure S := ⟨c,Subring.subset_closure hc⟩
    exact ⟨C a,by rw [coe_eval₂RingHom,eval₂_C]; rfl,fun n => by rw [coe_eval₂RingHom,eval₂_C]; rfl⟩
  · intro p
    simpa only [coe_eval₂RingHom,eval_map] using
      eval_limit f (fun _ => f) (fun _ => tendsto_const_nhds) p x xs hl
  · intro p hp
    apply Eventually.of_forall
    simpa only [coe_eval₂RingHom,eval_map] using
      basic_relation hx xs p (by rw [eval_map]; exact hp)

theorem adjoin_value {T : Finset ℝ} (h : Specializes S x xs T) (y : ℝ) :
    Specializes S x xs (insert y T) := by
  obtain ⟨A,r,f,g,hc,⟨a,ha,ha'⟩,ht,hl,hz⟩ := h
  obtain ⟨p,hp,hd,hq⟩ := simple_relation f g hl hz y
  obtain ⟨ys,hy,he⟩ : ∃ ys : ℕ → ℝ, Tendsto ys atTop (𝓝 y) ∧
      ∀ᶠ n in atTop, (p.map (g n)).eval (ys n) = 0 := by
    rcases hd with hd|rfl
    · exact approximate_roots f g hl p y hp hd
    · exact ⟨fun _ => y,tendsto_const_nhds, by simp⟩
  refine ⟨Polynomial A,_,eval₂RingHom f y,fun n => eval₂RingHom (g n) (ys n),
    ?_,⟨C a,by simp [ha],by simp [ha']⟩,?_,?_,?_⟩
  · intro c h'
    obtain ⟨b,hb,hb'⟩ := hc c h'
    exact ⟨C b,by simp [hb],by simp [hb']⟩
  · intro c h'
    rcases Finset.mem_insert.mp h' with rfl|hc'
    · exact ⟨X,by simp⟩
    obtain ⟨b,hb⟩ := ht c hc'
    exact ⟨C b,by simp [hb]⟩
  · intro q
    simpa only [coe_eval₂RingHom,eval_map] using eval_limit f g hl q y ys hy
  · intro q
    simpa only [coe_eval₂RingHom,eval_map] using hq ys he q

theorem specialize_family (hx : ¬ IsAlgebraic (Subring.closure S) x)
    (hl : Tendsto xs atTop (𝓝 x)) (T : Finset ℝ) : Specializes S x xs T := by
  induction T using Finset.induction_on with
  | empty => exact enter_axis hx hl
  | insert y _ _ ih => exact adjoin_value ih y

end ArithmeticCriticalObstruction

