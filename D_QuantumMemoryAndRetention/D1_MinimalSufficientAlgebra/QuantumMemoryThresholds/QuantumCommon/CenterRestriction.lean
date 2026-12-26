import QuantumCommon.CenterOrbit

namespace QuantumCommon
open CatalystCenterPetz
variable {h a b d m : ℕ} {K : Experiment h d} {X : Experiment h a} {Y : Experiment h b}

theorem coupled_restrict (hk : IsValidExperiment K) (f : Fin m → Fin h)
    {p q : Fin m} (e : CoupledRows (K ∘ f) p q) : CoupledRows K (f p) (f q) := by
  obtain ⟨w,_,h⟩ := (center_bounded_word (K := K ∘ f) (fun i => hk (f i)) p q).mp e
  exact ⟨_,center_word_star K (w.map f),by rw [List.map_map];exact h⟩

theorem lift_word {f : Fin m → Fin h} (w : List (Fin h))
    (hw : ∀ t ∈ w, ∃ p, f p = t) : ∃ z : List (Fin m), z.map f = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons t w ih =>
    obtain ⟨p,hp⟩ := hw t (by simp)
    obtain ⟨z,hz⟩ := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    exact ⟨p :: z,by simp only [List.map_cons,hp,hz]⟩

theorem coupled_small (hk : IsValidExperiment K) {i j : Fin h} (he : CoupledRows K i j) :
    ∃ m ≤ d+1, ∃ f : Fin m → Fin h, Function.Injective f ∧
      ∃ p q, f p = i ∧ f q = j ∧ CoupledRows (K ∘ f) p q := by
  classical
  obtain ⟨w,hw,hn⟩ := (center_bounded_word hk i j).mp he
  have hpos : (K j).rank ≠ 0 := by
    intro hz
    have hbot : LinearMap.range (K j).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hz
    obtain ⟨v,hv,hne⟩ := state_range_nonzero ((center_valid_iff K).mp hk j)
    rw [hbot] at hv
    exact hne hv
  let S := insert i (insert j w.toFinset)
  let e := (Fintype.equivFin ↥S).symm
  let f : Fin (Fintype.card ↥S) → Fin h := fun p => e p
  have lift (t) (ht : t ∈ S) : ∃ p, f p = t :=
    ⟨e.symm ⟨t,ht⟩,by simp [f]⟩
  obtain ⟨p,hp⟩ := lift i (by simp [S])
  obtain ⟨q,hq⟩ := lift j (by simp [S])
  obtain ⟨z,hz⟩ := lift_word (f := f) w (fun t ht => lift t (by simp [S,ht]))
  refine ⟨_,?_,f,fun _ _ h => e.injective (Subtype.ext h),p,q,hp,hq,
    _,center_word_star (K ∘ f) z,?_⟩
  · rw [Fintype.card_coe]
    have h₁ := Finset.card_insert_le i (insert j w.toFinset)
    have h₂ := Finset.card_insert_le j w.toFinset
    have h₃ := List.toFinset_card_le w
    have hdim : (K j).rank ≤ d := by simpa using Matrix.rank_le_card_width (K j)
    dsimp [S]
    omega
  · rw [← List.map_map,hz,Function.comp_apply,Function.comp_apply,hp,hq]
    exact hn

theorem pointwise_catalyst_iff (hb : 0 < b) (hd : 0 < d) (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K) :
    0 < catalyticAsymptoticRate X Y K ↔
    ∀ i j, CoupledRows K i j → (X i = X j → Y i = Y j) ∧
      LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin := by
  obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hd K
  constructor
  · intro hp i j h
    obtain ⟨u,v⟩ := (shared_fixed_positive hb hx he hy hk D).mp hp
    have e := (coactive_iff_coupled hk D i j).mpr h
    exact ⟨u i j e,v i j (.rel _ _ e)⟩
  · intro u
    exact fixed_positive_of_coactive hb hx hy hk D
      (fun i j e => (u i j ((coactive_iff_coupled hk D i j).mp e)).1)
      (fun i j e => (u i j ((coactive_iff_coupled hk D i j).mp e)).2)

/-- All three experiments are restricted, including the catalyst. -/
def RestrictionPass (X : Experiment h a) (Y : Experiment h b)
    (K : Experiment h d) (k : ℕ) : Prop :=
  ∀ m ≤ k, ∀ f : Fin m → Fin h, Function.Injective f →
    0 < catalyticAsymptoticRate (X ∘ f) (Y ∘ f) (K ∘ f)

theorem catalyst_restriction_iff (hb : 0 < b) (hd : 0 < d) (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K) :
    0 < catalyticAsymptoticRate X Y K ↔ RestrictionPass X Y K (d+1) := by
  have aux {m : ℕ} (f : Fin m → Fin h) :=
    pointwise_catalyst_iff (X := X ∘ f) (Y := Y ∘ f) (K := K ∘ f) hb hd (fun p => hx (f p))
      (fun p q => he (f p) (f q)) (fun p => hy (f p)) (fun p => hk (f p))
  rw [pointwise_catalyst_iff hb hd hx he hy hk]
  refine ⟨fun u _ _ f _ => (aux f).mpr (fun _ _ h => u _ _ (coupled_restrict hk f h)),?_⟩
  intro u i j hij
  obtain ⟨m,hm,f,hf,p,q,rfl,rfl,hpq⟩ := coupled_small hk hij
  exact (aux f).mp (u m hm f hf) p q hpq

end QuantumCommon
