import MizziFinal2Fixed

namespace MizziCore

section FirstReduction
variable {V W : Type*} {A : V → V → Prop} {B : W → W → Prop}

theorem first_iso_symm (h : Iso A B) : Iso B A := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm, ?_⟩
  intro x y
  have hh := (he (e.symm x) (e.symm y)).symm
  simpa using hh

theorem first_iso_trans {U : Type*} {C : U → U → Prop}
    (h : Iso A B) (h' : Iso B C) : Iso A C := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := h'
  exact ⟨e.trans f, fun x y => (he x y).trans (hf (e x) (e y))⟩

/-- If the cover is disconnected, a cover isomorphism restricts to an
    isomorphism between base graphs. No asymmetry assumption is needed. -/
theorem first_disconnected_iso (hsA : Simple A) (hsB : Simple B)
    (hcA : Connected A) (hcB : Connected B)
    (hnA : ¬ Connected (CDC A)) (hi : Iso (CDC A) (CDC B)) : Iso A B := by
  classical
  obtain ⟨e,he⟩ := hi
  have hnB : ¬ Connected (CDC B) := by
    intro h
    apply hnA
    intro x y
    have hh := reach2_map e.symm (fun u v h => by
      apply (he (e.symm u) (e.symm v)).mpr
      simpa using h) (h (e x) (e y))
    simpa [Reach2] using hh
  have hnon : Nonempty V := by
    by_contra h
    apply hnA
    intro x y
    exact False.elim (h ⟨x.1⟩)
  let z : V × Bool := (Classical.choice hnon,false)
  have hLift : ∀ y : V, ∃ b : Bool, Reach2 (CDC A) z (y,b) := cdc2_lift hcA z
  choose b hb using hLift
  let lift : V → V × Bool := fun x => (x,b x)
  have hl (x : V) : Reach2 (CDC A) z (lift x) := hb x
  have hm (x : V) : Reach2 (CDC B) (e z) (e (lift x)) :=
    reach2_map e (fun u v h => (he u v).mp h) (hl x)
  let f : V → W := fun x => (e (lift x)).1
  have hfi : Function.Injective f := by
    intro x y hxy
    have hh := cdc2_unique hsB hcB hnB (hm x) (hm y) hxy
    exact congrArg Prod.fst (e.injective hh)
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨c,hc'⟩ := cdc2_lift hcB (e z) y
    let w := e.symm (y,c)
    have hw : Reach2 (CDC A) z w := by
      have hh := reach2_map e.symm (fun u v h => by
        apply (he (e.symm u) (e.symm v)).mpr
        simpa using h) hc'
      simpa [w] using hh
    have hu : lift w.1 = w := cdc2_unique hsA hcA hnA (hl w.1) hw rfl
    refine ⟨w.1,?_⟩
    change (e (lift w.1)).1 = y
    rw [hu]
    simp [w]
  let g : V ≃ W := Equiv.ofBijective f ⟨hfi,hfs⟩
  refine ⟨g, ?_⟩
  intro x y
  exact (cdc2_component_adj hsA hcA hnA (hl x) (hl y)).symm.trans
    ((he (lift x) (lift y)).trans (cdc2_component_adj hsB hcB hnB (hm x) (hm y)))

theorem first_connected_cover (hsA : Simple A) (hsB : Simple B)
    (hcA : Connected A) (hcB : Connected B)
    (hn : ¬ Iso A B) (hi : Iso (CDC A) (CDC B)) : Connected (CDC A) := by
  classical
  by_contra h
  exact hn (first_disconnected_iso hsA hsB hcA hcB h hi)

/-- Relabel the second graph so that its adjacency is a column permutation
    of the first, and retain nonisomorphism and the coloring obstruction. -/
theorem first_column_reduction (hsA : Simple A) (hsB : Simple B)
    (hcA : Connected A) (hcB : Connected B)
    (hn : ¬ Iso A B) (hi : Iso (CDC A) (CDC B)) :
    ∃ (D : V → V → Prop) (s : Equiv.Perm V),
      Simple D ∧ Iso D B ∧ (¬ Iso D A) ∧ Twisted A s ∧
      (∀ x y, D x y ↔ A x (s y)) ∧ (¬ ∃ c, OrbitColor A s c) := by
  obtain ⟨f,g,hfg⟩ := connected_cover_tf (first_connected_cover hsA hsB hcA hcB hn hi) hi
  let D : V → V → Prop := fun x y => B (f x) (f y)
  let s : Equiv.Perm V := f.trans g.symm
  have hD : Simple D := ⟨fun x => hsB.1 (f x), fun x y => hsB.2 (f x) (f y)⟩
  have hDB : Iso D B := ⟨f, fun _ _ => Iff.rfl⟩
  have hDA : ¬ Iso D A := by
    intro h
    exact hn (first_iso_trans (first_iso_symm h) hDB)
  have hcol : ∀ x y, D x y ↔ A x (s y) := column_from_tf f g hfg
  have ht : Twisted A s := columnShift_symmetry hsA.2 hD.2 hcol
  exact ⟨D,s,hD,hDB,hDA,ht,hcol,noniso_forbids_orbit_color ht hcol hDA⟩

end FirstReduction

section FirstOrbit
variable {V : Type*} {A D : V → V → Prop} {s : Equiv.Perm V}

/-- A loopless column shift rules out all intra-orbit edges, irrespective
    of the order of the permutation: even exponents yield loops in A,
    odd exponents yield loops in D. -/
theorem first_orbit_independent [Finite V] (hsA : Simple A) (hsD : Simple D)
    (ht : Twisted A s) (hcol : ∀ x y, D x y ↔ A x (s y))
    {x y : V} (h : orbitClass s x = orbitClass s y) : ¬ A x y := by
  obtain ⟨n,hn⟩ := ((orbitClass_eq_iff s x y).mp h).exists_nat_pow_eq
  rw [← hn]
  intro he
  let m := n / 2
  by_cases hp : n % 2 = 0
  · have hnm : n = m + m := by dsimp [m]; omega
    rw [hnm, pow_add, Equiv.Perm.mul_apply] at he
    exact hsA.1 ((s ^ m) x) ((twisted_shift (twisted_pow ht m) x ((s ^ m) x)).mpr he)
  · have hnm : n = m + (1 + m) := by dsimp [m]; omega
    rw [hnm, pow_add, pow_add, pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at he
    have hh := (twisted_shift (twisted_pow ht m) x (s ((s ^ m) x))).mpr he
    exact hsD.1 ((s ^ m) x) ((hcol _ _).mpr hh)

theorem first_actual_odd_cycle [Finite V] (hsA : Simple A) (hsD : Simple D)
    (ht : Twisted A s) (hcol : ∀ x y, D x y ↔ A x (s y))
    (hn : ¬ ∃ c, OrbitColor A s c) :
    ∃ k, k % 2 = 1 ∧ Nonempty (Cycle (movedOrbitGraph A s).Adj k) := by
  apply quotient_projection_odd_cycle s (orbitClass s) (movedOrbitGraph A s)
    (orbitClass_shift s) _ hn
  intro x y hxy hx hy
  change (SimpleGraph.fromRel (orbitEdge A s)).Adj (orbitClass s x) (orbitClass s y)
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨?_, Or.inl ⟨x,y,rfl,rfl,hx,hy,hxy⟩⟩
  intro he
  exact first_orbit_independent hsA hsD ht hcol he hxy

end FirstOrbit

#print axioms first_iso_symm
#print axioms first_iso_trans
#print axioms first_disconnected_iso
#print axioms first_connected_cover
#print axioms first_column_reduction
#print axioms first_orbit_independent
#print axioms first_actual_odd_cycle

end MizziCore
