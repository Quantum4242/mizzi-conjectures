import MizziFirstReduction
import Mathlib.Data.Nat.Factorization.Basic

namespace MizziCore

section TwoPowerReduction
variable {V : Type*} {A D : V → V → Prop} {s : Equiv.Perm V}

/-- Relabel D to absorb the odd part of the order of the column permutation. -/
theorem first_two_power_reduction [Finite V] (hsA : Simple A) (hsD : Simple D)
    (ht : Twisted A s) (hcol : ∀ x y, D x y ↔ A x (s y))
    (hn : ¬ Iso D A) :
    ∃ (E : V → V → Prop) (t : Equiv.Perm V) (a : ℕ),
      Simple E ∧ Iso E D ∧ (¬ Iso E A) ∧ Twisted A t ∧
      t ^ (2 ^ a) = 1 ∧ (∀ x y, E x y ↔ A x (t y)) ∧
      (¬ ∃ c, OrbitColor A t c) := by
  classical
  obtain ⟨a, q, hq, horder⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos s).ne'
  obtain ⟨m, hm⟩ := hq
  have hq' : q = m + (1 + m) := by omega
  let r : Equiv.Perm V := s ^ m
  let t : Equiv.Perm V := s ^ q
  let E : V → V → Prop := fun x y => D (r x) (r y)
  have hE : Simple E := ⟨fun x => hsD.1 (r x), fun x y => hsD.2 (r x) (r y)⟩
  have hi : Iso E D := ⟨r, fun _ _ => Iff.rfl⟩
  have hnE : ¬ Iso E A := by
    intro h
    exact hn (first_iso_trans (first_iso_symm hi) h)
  have ht' : Twisted A t := twisted_pow ht q
  have hp : t ^ (2 ^ a) = 1 := by
    dsimp [t]
    rw [← pow_mul, mul_comm q (2 ^ a), ← horder]
    exact pow_orderOf_eq_one s
  have hEcol (x y : V) : E x y ↔ A x (t y) := by
    calc
      E x y ↔ A (r x) (s (r y)) := hcol _ _
      _ ↔ A x (r (s (r y))) := twisted_shift (twisted_pow ht m) _ _
      _ ↔ A x (t y) := by
        have he : r (s (r y)) = t y := by
          calc
            r (s (r y)) = ((s ^ m) * ((s ^ 1) * (s ^ m))) y := by
              simp only [r, Equiv.Perm.mul_apply, pow_one]
            _ = (s ^ (m + (1 + m))) y := by rw [← pow_add, ← pow_add]
            _ = t y := by simp only [t, hq']
        rw [he]
  exact ⟨E,t,a,hE,hi,hnE,ht',hp,hEcol,noniso_forbids_orbit_color ht' hEcol hnE⟩

end TwoPowerReduction

section OrbitCoordinates
variable {V : Type*} {A : V → V → Prop}

/-- Local period, not the order of the entire permutation. -/
noncomputable def firstOrbitLength (s : Equiv.Perm V) (x : V) : ℕ := by
  classical
  exact orderOf (s.cycleOf x)

theorem first_orbitLength_pos [Finite V] (s : Equiv.Perm V) (x : V) :
    0 < firstOrbitLength s x := by
  classical
  unfold firstOrbitLength
  exact orderOf_pos _

/-- Every moved orbit of a permutation annihilated by 2^a has even period. -/
theorem first_orbitLength_two_power [Fintype V] (s : Equiv.Perm V)
    {a : ℕ} (hp : s ^ (2 ^ a) = 1) {x : V} (hx : s x ≠ x) :
    ∃ b : ℕ, 0 < b ∧ b ≤ a ∧ firstOrbitLength s x = 2 ^ b := by
  classical
  have hd : orderOf (s.cycleOf x) ∣ 2 ^ a :=
    (Equiv.Perm.orderOf_cycleOf_dvd_orderOf s x).trans ((orderOf_dvd_iff_pow_eq_one).mpr hp)
  obtain ⟨b,hba,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hb0 : 0 < b := by
    by_contra h
    have hz : b = 0 := by omega
    rw [hz, pow_zero] at hb
    have he := orderOf_eq_one_iff.mp hb
    apply hx
    have hself := Equiv.Perm.cycleOf_apply_self s x
    rw [he, Equiv.Perm.one_apply] at hself
    exact hself.symm
  have hlen : firstOrbitLength s x = orderOf (s.cycleOf x) := by
    unfold firstOrbitLength
    apply congrArg (fun d : DecidableRel s.SameCycle =>
      orderOf (@Equiv.Perm.cycleOf V s d x))
    funext u v
    exact Subsingleton.elim _ _
  exact ⟨b, hb0, hba, hlen.trans hb⟩

/-- Equality of two orbit labels implies congruence modulo the local period. -/
theorem first_label_mod_eq [Fintype V] (s : Equiv.Perm V) {x : V}
    (hx : s x ≠ x) {i j : ℕ} (hij : (s ^ i) x = (s ^ j) x) :
    i % firstOrbitLength s x = j % firstOrbitLength s x := by
  classical
  have hmove : (s.cycleOf x) x ≠ x := by
    rw [Equiv.Perm.cycleOf_apply_self]
    exact hx
  have he : ((s.cycleOf x) ^ i) x = ((s.cycleOf x) ^ j) x := by
    simpa only [Equiv.Perm.cycleOf_pow_apply_self] using hij
  have hpow : (s.cycleOf x) ^ i = (s.cycleOf x) ^ j :=
    (Equiv.Perm.IsCycle.pow_eq_pow_iff (s.isCycle_cycleOf hx)).mpr ⟨x, hmove, he⟩
  have hm := (isOfFinOrder_of_finite (s.cycleOf x)).pow_eq_pow_iff_modEq.mp hpow
  have hlen : firstOrbitLength s x = orderOf (s.cycleOf x) := by
    unfold firstOrbitLength
    apply congrArg (fun d : DecidableRel s.SameCycle =>
      orderOf (@Equiv.Perm.cycleOf V s d x))
    funext u v
    exact Subsingleton.elim _ _
  rw [hlen]
  simpa only [Nat.ModEq] using hm

/-- Reducing a label by the local period does not change the vertex. -/
theorem first_label_mod_apply (s : Equiv.Perm V) (x : V) (i : ℕ) :
    (s ^ (i % firstOrbitLength s x)) x = (s ^ i) x := by
  classical
  exact Equiv.Perm.pow_mod_orderOf_cycleOf_apply s i x

/-- The same local labels enumerate the entire orbit. -/
theorem first_local_label_surjective [Finite V] (s : Equiv.Perm V) {x y : V}
    (h : orbitClass s x = orbitClass s y) :
    ∃ i : Fin (firstOrbitLength s x), (s ^ i.val) x = y := by
  obtain ⟨j,hj⟩ := ((orbitClass_eq_iff s x y).mp h).exists_nat_pow_eq
  exact ⟨⟨j % firstOrbitLength s x, Nat.mod_lt _ (first_orbitLength_pos s x)⟩,
    (first_label_mod_apply s x j).trans hj⟩

/-- All natural-number labels are valid coordinates modulo a common divisor. -/
theorem first_label_common_mod [Fintype V] (s : Equiv.Perm V) {x : V}
    (hx : s x ≠ x) {L i j : ℕ} (hd : L ∣ firstOrbitLength s x)
    (hij : (s ^ i) x = (s ^ j) x) : i % L = j % L := by
  have h := congrArg (fun n : ℕ => n % L) (first_label_mod_eq s hx hij)
  simpa only [Nat.mod_mod_of_dvd _ hd] using h

/-- Choose a representative of each actual quotient-cycle orbit and an allowed
    edge constant to the next orbit. No labelled-layout assumption remains. -/
theorem first_cycle_representatives [Finite V] {s : Equiv.Perm V}
    (hs : ∀ x y, A x y ↔ A y x) {k : ℕ}
    (C : Cycle (movedOrbitGraph A s).Adj k) :
    ∃ (rep : ℕ → V) (c : ℕ → ℕ),
      (∀ i, i < k → s (rep i) ≠ rep i) ∧
      (∀ i j, i < k → j < k → orbitClass s (rep i) = orbitClass s (rep j) → i = j) ∧
      (∀ i, i + 1 < k → A (rep i) ((s ^ c i) (rep (i+1)))) ∧
      A (rep (k-1)) ((s ^ c (k-1)) (rep 0)) := by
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
  have hlab (i : ℕ) (hi : i < k) : ∃ a : ℕ, (s ^ a) (rep (j i)) = y i hi := by
    have hh : orbitClass s (rep (j i)) = orbitClass s (y i hi) := by
      rw [horb (j i) (hj i), hy i hi]
    exact ((orbitClass_eq_iff s _ _).mp hh).exists_nat_pow_eq
  choose a ha using hlab
  let c : ℕ → ℕ := fun i => if hi : i < k then a i hi else a 0 (by omega)
  have hedge (i : ℕ) (hi : i < k) : A (rep i) ((s ^ c i) (rep (j i))) := by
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

end OrbitCoordinates

#print axioms first_two_power_reduction
#print axioms first_orbitLength_pos
#print axioms first_orbitLength_two_power
#print axioms first_label_mod_eq
#print axioms first_label_mod_apply
#print axioms first_local_label_surjective
#print axioms first_label_common_mod
#print axioms first_cycle_representatives

end MizziCore
