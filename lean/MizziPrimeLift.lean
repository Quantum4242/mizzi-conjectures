import MizziPrimeQuotient

namespace MizziCore

section PrimeLift
variable {V : Type*} {A : V → V → Prop} {s : Equiv.Perm V} {p : ℕ}

/-- An edge with labels 0,c supplies all edges whose labels sum to c modulo p. -/
theorem prime_reflection_edge (ht : Twisted A s) (hp : s ^ p = 1)
    {x y : V} (c a : Fin p) (he : A x ((s ^ c.val) y)) :
    A ((s ^ a.val) x) ((s ^ (reflection c a).val) y) := by
  apply (twisted_shift (twisted_pow ht a.val) _ _).mpr
  rw [← Equiv.Perm.mul_apply, ← pow_add]
  have hc := c.isLt
  have ha := a.isLt
  have hsum : a.val + (reflection c a).val = c.val ∨
      a.val + (reflection c a).val = p + c.val := by
    change a.val + rv p c.val a.val = c.val ∨
      a.val + rv p c.val a.val = p + c.val
    unfold rv
    split <;> omega
  rcases hsum with h | h
  · rw [h]; exact he
  · rw [h, pow_add, hp, one_mul]; exact he

/-- For equal orbit sizes there is no need for a residue-selection function:
    the earlier pathLabel already gives actual labels in every block. -/
def primeLayout [Fintype V] (hp : p.Prime) (hord : orderOf s = p)
    (ht : Twisted A s) {k : ℕ} (hk : 3 ≤ k) (ho : k % 2 = 1)
    (rep : ℕ → V) (c : ℕ → Fin p)
    (hm : ∀ i, i < k → s (rep i) ≠ rep i)
    (hd : ∀ i j, i < k → j < k → orbitClass s (rep i) = orbitClass s (rep j) → i = j)
    (he : ∀ i, i + 1 < k → A (rep i) ((s ^ (c i).val) (rep (i+1))))
    (hc : A (rep (k-1)) ((s ^ (c (k-1)).val) (rep 0)))
    (base : Fin p) (hb : base.val = 0) :
    Layout A k (reflection (pathCenter base c k)) where
  v i x := (s ^ (pathLabel base c i x).val) (rep i)
  distinct := by
    intro i j x y hi hj h
    have hclasses : orbitClass s (rep i) = orbitClass s (rep j) := by
      calc
        orbitClass s (rep i) = orbitClass s ((s ^ (pathLabel base c i x).val) (rep i)) :=
          (orbitClass_pow s (rep i) _).symm
        _ = orbitClass s ((s ^ (pathLabel base c j y).val) (rep j)) := congrArg (orbitClass s) h
        _ = orbitClass s (rep j) := orbitClass_pow s (rep j) _
    have hij := hd i j hi hj hclasses
    subst j
    exact ⟨rfl, pathLabel_injective base c i (prime_orbit_label_injective hp hord (hm i hi) h)⟩
  step := by
    intro i x hi
    rw [pathLabel_step]
    exact prime_reflection_edge ht (by exact (orderOf_dvd_iff_pow_eq_one).mp (by simp [hord])) _ _ (he i hi)
  close := by
    intro x
    rw [pathLabel_zero base hb]
    have h := prime_reflection_edge ht (by exact (orderOf_dvd_iff_pow_eq_one).mp (by simp [hord]))
      (c (k-1)) (pathLabel base c (k-1) x) hc
    rw [← pathLabel_step, show k-1+1 = k by omega] at h
    have hlast : pathLabel base c k x = reflection (pathCenter base c k) x := by
      simp [pathLabel, show k % 2 ≠ 0 by omega]
    rw [hlast] at h
    exact h

/-- Choose a representative of each actual quotient-cycle orbit and an allowed
    edge constant to the next orbit. No labelled-layout assumption remains. -/
theorem prime_cycle_representatives [Finite V] (hord : orderOf s = p)
    (hs : ∀ x y, A x y ↔ A y x) {k : ℕ}
    (C : Cycle (movedOrbitGraph A s).Adj k) :
    ∃ (rep : ℕ → V) (c : ℕ → Fin p),
      (∀ i, i < k → s (rep i) ≠ rep i) ∧
      (∀ i j, i < k → j < k → orbitClass s (rep i) = orbitClass s (rep j) → i = j) ∧
      (∀ i, i + 1 < k → A (rep i) ((s ^ (c i).val) (rep (i+1)))) ∧
      A (rep (k-1)) ((s ^ (c (k-1)).val) (rep 0)) := by
  classical
  have hk := C.length_ge
  let j : ℕ → ℕ := fun i => if i+1 < k then i+1 else 0
  have hj (i : ℕ) : j i < k := by
    dsimp [j]
    split <;> omega
  have hstep (i : ℕ) (hi : i < k) : (movedOrbitGraph A s).Adj (C.vertex i) (C.vertex (j i)) := by
    by_cases h : i+1 < k
    · simpa only [j, if_pos h] using C.step i h
    · have hi' : i = k-1 := by omega
      have hj0 : j i = 0 := by simp [j, h]
      rw [hj0, hi']
      exact C.close
  have hw (i : ℕ) (hi : i < k) : ∃ x y,
      orbitClass s x = C.vertex i ∧ orbitClass s y = C.vertex (j i) ∧
      s x ≠ x ∧ s y ≠ y ∧ A x y :=
    movedOrbitGraph_witness hs (hstep i hi)
  choose x y hx hy hmx hmy hA using hw
  let rep : ℕ → V := fun i => if hi : i < k then x i hi else x 0 (by omega)
  have hrep (i : ℕ) (hi : i < k) : rep i = x i hi := by simp [rep, hi]
  have horb (i : ℕ) (hi : i < k) : orbitClass s (rep i) = C.vertex i := by
    rw [hrep i hi]; exact hx i hi
  have hlab (i : ℕ) (hi : i < k) : ∃ a : Fin p, (s ^ a.val) (rep (j i)) = y i hi := by
    apply prime_orbit_label_surjective hord
    rw [horb (j i) (hj i), hy i hi]
  choose a ha using hlab
  let c : ℕ → Fin p := fun i => if hi : i < k then a i hi else a 0 (by omega)
  have hedge (i : ℕ) (hi : i < k) : A (rep i) ((s ^ (c i).val) (rep (j i))) := by
    have hc : c i = a i hi := by simp [c, hi]
    rw [hrep i hi, hc, ha i hi]
    exact hA i hi
  refine ⟨rep, c, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hrep i hi]; exact hmx i hi
  · intro i l hi hl h
    apply C.distinct i l hi hl
    rw [← horb i hi, ← horb l hl]; exact h
  · intro i hi
    simpa only [j, if_pos hi] using hedge i (by omega)
  · have hi : k-1 < k := by omega
    have hn : ¬ k-1+1 < k := by omega
    simpa only [j, if_neg hn] using hedge (k-1) hi

/-- Actual prime-order quotient cycle yields the entire disjoint cycle packing. -/
theorem prime_cycle_packing [Fintype V] (hp : p.Prime) (hord : orderOf s = p)
    (ht : Twisted A s) (hs : ∀ x y, A x y ↔ A y x)
    (hpo : p % 2 = 1) {k : ℕ} (ho : k % 2 = 1)
    (C : Cycle (movedOrbitGraph A s).Adj k) :
    ∃ c0 : Cycle A k, ∃ ds : Fin (p/2) → Cycle A (2*k),
      (∀ i, Separate c0 (ds i)) ∧ (∀ i j, i ≠ j → Separate (ds i) (ds j)) := by
  obtain ⟨rep, c, hm, hd, he, hc⟩ := prime_cycle_representatives hord hs C
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by omega
  let base : Fin p := ⟨0, by omega⟩
  exact odd_layout_packing (pathCenter base c k)
    (primeLayout hp hord ht C.length_ge ho rep c hm hd he hc base rfl) C.length_ge hp3 hpo

/-- Connected-cover case, now with the strengthened conclusion and no orbit
    labels, quotient graph or layout in the assumptions. -/
theorem connected_cover_full_packing [Fintype V] (hs : Simple A)
    (hc : Connected (CDC A)) (hu : UnstableAsymmetric A) :
    ∃ p k : ℕ, p.Prime ∧ p % 2 = 1 ∧ 3 ≤ k ∧ k % 2 = 1 ∧
      ∃ c0 : Cycle A k, ∃ ds : Fin (p/2) → Cycle A (2*k),
        (∀ i, Separate c0 (ds i)) ∧ (∀ i j, i ≠ j → Separate (ds i) (ds j)) := by
  obtain ⟨p, s, hp, hpo, hord, ht, k, ho, ⟨C⟩⟩ := connected_cover_actual_prime_cycle hs hc hu
  exact ⟨p, k, hp, hpo, C.length_ge, ho, prime_cycle_packing hp hord ht hs.2 hpo ho C⟩

theorem connected_cover_strengthened [Fintype V] (hs : Simple A)
    (hc : Connected (CDC A)) (hu : UnstableAsymmetric A) :
    ∃ k, 3 ≤ k ∧ k % 2 = 1 ∧ HasMixed A k := by
  obtain ⟨p, k, hp, hpo, hk, ho, c0, ds, hd, _⟩ := connected_cover_full_packing hs hc hu
  have hp2 := hp.two_le
  let i : Fin (p/2) := ⟨0, by omega⟩
  exact ⟨k, hk, ho, c0, ds i, hd i⟩

end PrimeLift

#print axioms prime_reflection_edge
#print axioms primeLayout
#print axioms prime_cycle_representatives
#print axioms prime_cycle_packing
#print axioms connected_cover_full_packing
#print axioms connected_cover_strengthened

end MizziCore
