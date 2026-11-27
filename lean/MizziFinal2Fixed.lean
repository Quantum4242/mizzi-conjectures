import MizziPrimeLift

namespace MizziCore

section Final2
variable {V : Type*} {A : V → V → Prop}

/-- Finite-walk reachability in the elementary representation of Connected. -/
def Reach2 {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ∃ n : ℕ, ∃ f : ℕ → X,
    f 0 = x ∧ f n = y ∧ ∀ i, i < n → R (f i) (f (i+1))

theorem reach2_refl {X : Type*} (R : X → X → Prop) (x : X) : Reach2 R x x := by
  exact ⟨0, fun _ => x, rfl, rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩

theorem reach2_edge {X : Type*} {R : X → X → Prop} {x y : X} (h : R x y) : Reach2 R x y := by
  refine ⟨1, fun i => if i = 0 then x else y, by simp, by simp, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  simpa using h

theorem reach2_symm {X : Type*} {R : X → X → Prop}
    (hs : ∀ x y, R x y ↔ R y x) {x y : X} (h : Reach2 R x y) : Reach2 R y x := by
  obtain ⟨n,f,h0,hn,he⟩ := h
  refine ⟨n, fun i => f (n-i), by simpa using hn, by simpa using h0, ?_⟩
  intro i hi
  have h := he (n-(i+1)) (by omega)
  rw [show n-(i+1)+1 = n-i by omega] at h
  exact (hs _ _).mp h

theorem reach2_trans {X : Type*} {R : X → X → Prop} {x y z : X}
    (h : Reach2 R x y) (h' : Reach2 R y z) : Reach2 R x z := by
  obtain ⟨n,f,h0,hn,hf⟩ := h
  obtain ⟨m,g,g0,gm,hg⟩ := h'
  let t : ℕ → X := fun i => if i < n then f i else g (i-n)
  have hjoin : f n = g 0 := hn.trans g0.symm
  refine ⟨n+m,t,?_,?_,?_⟩
  · by_cases h : 0 < n
    · simpa [t,h] using h0
    · have hn0 : n = 0 := by omega
      have hxy : x = y := by
        rw [hn0] at hn
        exact h0.symm.trans hn
      simpa [t,h,hn0] using g0.trans hxy.symm
  · have h : ¬ n+m < n := by omega
    simpa [t,h] using gm
  · intro i hi
    by_cases h : i < n
    · by_cases h' : i+1 < n
      · simpa [t,h,h'] using hf i h
      · have he : i+1 = n := by omega
        have hh := hf i h
        rw [he,hjoin] at hh
        simpa [t,h,h',he] using hh
    · have h' : ¬ i+1 < n := by omega
      have hh := hg (i-n) (by omega)
      have he : i-n+1 = i+1-n := by omega
      simpa [t,h,h',he] using hh

theorem reach2_map {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop}
    (f : X → Y) (hf : ∀ x y, R x y → S (f x) (f y))
    {x y : X} (h : Reach2 R x y) : Reach2 S (f x) (f y) := by
  obtain ⟨n,g,h0,hn,he⟩ := h
  exact ⟨n,fun i => f (g i), congrArg f h0, congrArg f hn, fun i hi => hf _ _ (he i hi)⟩

theorem cdc2_symm (hs : Simple A) (x y : V × Bool) : CDC A x y ↔ CDC A y x := by
  exact and_congr ⟨Ne.symm,Ne.symm⟩ (hs.2 _ _)

private theorem bool2_flip (b c : Bool) (h : b ≠ c) : c = !b := by
  cases b <;> cases c <;> simp_all

private theorem bool2_cases (b c : Bool) : c = b ∨ c = !b := by
  cases b <;> cases c <;> decide

private theorem bool2_ne_flip (b : Bool) : b ≠ !b := by
  cases b <;> decide

private theorem bool2_eq_flip_iff (a b : Bool) : a = b ↔ (!a) = (!b) := by
  cases a <;> cases b <;> decide

/-- Every base walk has a lift from either layer of its starting vertex. -/
theorem cdc2_lift (hc : Connected A) (z : V × Bool) (y : V) :
    ∃ b : Bool, Reach2 (CDC A) z (y,b) := by
  obtain ⟨n,f,h0,hn,he⟩ := hc z.1 y
  let b : ℕ → Bool := fun i => if i % 2 = 0 then z.2 else !z.2
  have hb (i : ℕ) : b i ≠ b (i+1) := by
    by_cases h : i % 2 = 0
    · have h' : ¬ (i+1) % 2 = 0 := by omega
      dsimp [b]
      rw [if_pos h,if_neg h']
      cases z.2 <;> decide
    · have h' : (i+1) % 2 = 0 := by omega
      dsimp [b]
      rw [if_neg h,if_pos h']
      cases z.2 <;> decide
  refine ⟨b n,n,fun i => (f i,b i),?_,?_,?_⟩
  · exact Prod.ext h0 (by simp [b])
  · exact Prod.ext hn rfl
  · intro i hi
    exact ⟨hb i,he i hi⟩

theorem cdc2_flip_reach {x y : V × Bool} (h : Reach2 (CDC A) x y) :
    Reach2 (CDC A) (coverFlip V x) (coverFlip V y) :=
  reach2_map (coverFlip V) (fun x y h => (coverFlip_adj (B := A) x y).mpr h) h

/-- Reaching the other lift of any vertex forces the entire cover to be connected. -/
theorem cdc2_cross_connected (hs : Simple A) (hc : Connected A) (z : V × Bool)
    (h : Reach2 (CDC A) z (coverFlip V z)) : Connected (CDC A) := by
  have hall (w : V × Bool) : Reach2 (CDC A) z w := by
    obtain ⟨b,hb⟩ := cdc2_lift hc z w.1
    rcases bool2_cases b w.2 with he | he
    · have hw : w = (w.1,b) := Prod.ext rfl he
      rw [hw]; exact hb
    · have hw : w = coverFlip V (w.1,b) := Prod.ext rfl he
      rw [hw]; exact reach2_trans h (cdc2_flip_reach hb)
  intro x y
  exact reach2_trans (reach2_symm (cdc2_symm hs) (hall x)) (hall y)

/-- Each component of a disconnected cover contains at most one lift of each vertex. -/
theorem cdc2_unique (hs : Simple A) (hc : Connected A) (hn : ¬ Connected (CDC A))
    {z x y : V × Bool} (hx : Reach2 (CDC A) z x) (hy : Reach2 (CDC A) z y)
    (h : x.1 = y.1) : x = y := by
  by_cases hb : x.2 = y.2
  · exact Prod.ext h hb
  · have he : y = coverFlip V x := Prod.ext h.symm (bool2_flip _ _ hb)
    rw [he] at hy
    exact False.elim (hn (cdc2_cross_connected hs hc x
      (reach2_trans (reach2_symm (cdc2_symm hs) hx) hy)))

/-- Within one component, base adjacency determines cover adjacency. -/
theorem cdc2_component_adj (hs : Simple A) (hc : Connected A) (hn : ¬ Connected (CDC A))
    {z x y : V × Bool} (hx : Reach2 (CDC A) z x) (hy : Reach2 (CDC A) z y) :
    CDC A x y ↔ A x.1 y.1 := by
  constructor
  · exact fun h => h.2
  · intro he
    have hstep : CDC A x (y.1,!x.2) := ⟨bool2_ne_flip x.2,he⟩
    have hu := cdc2_unique hs hc hn (reach2_trans hx (reach2_edge hstep)) hy rfl
    rw [hu] at hstep
    exact hstep

/-- In the disconnected case each component is isomorphic to the base. Every
cover automorphism therefore fixes the base projection when the base is asymmetric. -/
theorem cdc2_projection_fixed (hs : Simple A) (hc : Connected A)
    (hn : ¬ Connected (CDC A)) (ha : Asymmetric A)
    (e : (V × Bool) ≃ (V × Bool))
    (he : ∀ x y, CDC A x y ↔ CDC A (e x) (e y)) (z : V × Bool) : (e z).1 = z.1 := by
  classical
  have hLift : ∀ y : V, ∃ b : Bool, Reach2 (CDC A) z (y,b) := cdc2_lift hc z
  choose b hb using hLift
  let lift : V → V × Bool := fun x => (x,b x)
  have hl (x : V) : Reach2 (CDC A) z (lift x) := hb x
  have hm (x : V) : Reach2 (CDC A) (e z) (e (lift x)) :=
    reach2_map e (fun u v h => (he u v).mp h) (hl x)
  let f : V → V := fun x => (e (lift x)).1
  have hfi : Function.Injective f := by
    intro x y hxy
    have hh := cdc2_unique hs hc hn (hm x) (hm y) hxy
    exact congrArg Prod.fst (e.injective hh)
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨c,hc'⟩ := cdc2_lift hc (e z) y
    let w := e.symm (y,c)
    have hw : Reach2 (CDC A) z w := by
      have hh := reach2_map e.symm (fun u v h => by
        apply (he (e.symm u) (e.symm v)).mpr
        simpa using h) hc'
      simpa [w] using hh
    have hu : lift w.1 = w := cdc2_unique hs hc hn (hl w.1) hw rfl
    refine ⟨w.1,?_⟩
    change (e (lift w.1)).1 = y
    rw [hu]
    simp [w]
  let g : V ≃ V := Equiv.ofBijective f ⟨hfi,hfs⟩
  have hg : ∀ x y, A x y ↔ A (g x) (g y) := by
    intro x y
    exact (cdc2_component_adj hs hc hn (hl x) (hl y)).symm.trans
      ((he (lift x) (lift y)).trans (cdc2_component_adj hs hc hn (hm x) (hm y)))
  have hz : lift z.1 = z := cdc2_unique hs hc hn (hl z.1) (reach2_refl _ _) rfl
  have hh := ha g hg z.1
  change (e (lift z.1)).1 = z.1 at hh
  rwa [hz] at hh

/-- Disconnected canonical double covers of connected asymmetric graphs are stable. -/
theorem cdc2_disconnected_stable (hs : Simple A) (hc : Connected A)
    (hn : ¬ Connected (CDC A)) (hu : UnstableAsymmetric A) : False := by
  obtain ⟨ha,e,he,hm,hf⟩ := hu
  have hp (z : V × Bool) : (e z).1 = z.1 := cdc2_projection_fixed hs hc hn ha e he z
  have hpair (x : V) (b : Bool) :
      ((e (x,b)).2 = b) ↔ ((e (x,!b)).2 = !b) := by
    have hne : (e (x,b)).2 ≠ (e (x,!b)).2 := by
      intro h
      have hh : e (x,b) = e (x,!b) := Prod.ext ((hp (x,b)).trans (hp (x,!b)).symm) h
      have hb := congrArg Prod.snd (e.injective hh)
      cases b <;> simp at hb
    have hflip := bool2_flip _ _ hne
    rw [hflip]
    exact bool2_eq_flip_iff (e (x,b)).2 b
  obtain ⟨z,hz⟩ := hm
  have hz' : (e z).2 ≠ z.2 := fun h => hz (Prod.ext (hp z) h)
  obtain ⟨w,hw⟩ := hf
  obtain ⟨b,n,f,h0,hn',hstep⟩ := cdc2_lift hc z w.1
  have h := layer_agree_walk e he f n hstep
  rw [h0,hn'] at h
  have hb : (e (w.1,b)).2 ≠ b := fun hh => hz' (h.mpr hh)
  have hw' : (e w).2 ≠ w.2 := by
    rcases bool2_cases b w.2 with hh | hh
    · have hw0 : w = (w.1,b) := Prod.ext rfl hh
      rw [hw0]; exact hb
    · have hw0 : w = (w.1,!b) := Prod.ext rfl hh
      rw [hw0]
      exact fun hh => hb ((hpair w.1 b).mpr hh)
  exact hw (Prod.ext (hp w) (bool2_flip _ _ (Ne.symm hw')))

theorem cdc2_connected_of_unstable (hs : Simple A) (hc : Connected A)
    (hu : UnstableAsymmetric A) : Connected (CDC A) := by
  classical
  by_contra hn
  exact cdc2_disconnected_stable hs hc hn hu

end Final2

/-- End-to-end full packing theorem without a connected-cover hypothesis. -/
theorem full_packing_final [Fintype V] {A : V → V → Prop}
    (hs : Simple A) (hc : Connected A) (hu : UnstableAsymmetric A) :
    ∃ p k : ℕ, p.Prime ∧ p % 2 = 1 ∧ 3 ≤ k ∧ k % 2 = 1 ∧
      ∃ c0 : Cycle A k, ∃ ds : Fin (p/2) → Cycle A (2*k),
        (∀ i, Separate c0 (ds i)) ∧ (∀ i j, i ≠ j → Separate (ds i) (ds j)) :=
  connected_cover_full_packing hs (cdc2_connected_of_unstable hs hc hu) hu

theorem strengthened2_final : Strengthened2 := by
  intro n A hs hc hu
  exact connected_cover_strengthened hs (cdc2_connected_of_unstable hs hc hu) hu

theorem original2_final : Original2 := by
  intro n A hs hc hu
  obtain ⟨k,hk,ho,c,d,_⟩ := strengthened2_final n A hs hc hu
  exact ⟨k,hk,ho,⟨c⟩,⟨d⟩⟩

#print axioms cdc2_lift
#print axioms cdc2_cross_connected
#print axioms cdc2_unique
#print axioms cdc2_component_adj
#print axioms cdc2_projection_fixed
#print axioms cdc2_disconnected_stable
#print axioms cdc2_connected_of_unstable
#print axioms full_packing_final
#print axioms strengthened2_final
#print axioms original2_final

end MizziCore
