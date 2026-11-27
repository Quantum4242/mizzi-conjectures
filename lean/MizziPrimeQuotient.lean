import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Lean.Elab.Tactic.Omega

/-! Orbit repair: 33 of 36 axiom audits passed in the user's online run.
The three odd-cycle audits were affected by parsing and API errors.
Only OddWalkReduction is changed below. The repair is not yet compiled. -/

/-! Orbit revision: the user supplied clean audits for all 27 earlier targets.
The appended nine audits are new and have NOT been compiled here.
Original1, Original2 and Strengthened2 remain unproved in this file. -/

/-! Bridge revision. The original core below is unchanged except for this
notice. User reported successful core and bridge axiom audits in the online editor.
Cover revision: coverFlip_adj passed; layer_agree_edge hit simp recursion.
This fix isolates Boolean reasoning in two finite truth-table lemmas.
The revised cover section is UNCOMPILED in the authoring environment.
The original conjectures remain unproved in Lean. -/

/-!
Mizzi, arXiv:2603.27559v4, Section 7.
PARTIAL formalization, NOT an end-to-end proof of the two conjectures.
The theorems below prove the central reflection/cycle-lifting argument
conditional on a labelled layout. The original conjectures are stated as
Prop definitions at the end; no proof of those definitions is claimed.
This file has not been compiled in the authoring environment.
-/

namespace MizziCore

variable {V X : Type*}

/-- A simple cycle, allowing extra chords in the ambient graph. -/
structure Cycle (A : V → V → Prop) (n : ℕ) where
  vertex : ℕ → V
  length_ge : 3 ≤ n
  distinct : ∀ i j, i < n → j < n → vertex i = vertex j → i = j
  step : ∀ i, i + 1 < n → A (vertex i) (vertex (i + 1))
  close : A (vertex (n - 1)) (vertex 0)

/-- Disjointness is about vertices, not just edges. -/
def Separate {A : V → V → Prop} {n m : ℕ}
    (c : Cycle A n) (d : Cycle A m) : Prop :=
  ∀ i j, i < n → j < m → c.vertex i ≠ d.vertex j

/-- Reparametrized paths through distinct orbit blocks. The last edge
returns to the initial block with label R x. This is the hypothesis
which the graph-theoretic orbit reduction must still establish. -/
structure Layout (A : V → V → Prop) (k : ℕ) (R : X → X) where
  v : ℕ → X → V
  distinct : ∀ i j x y, i < k → j < k →
    v i x = v j y → i = j ∧ x = y
  step : ∀ i x, i + 1 < k → A (v i x) (v (i + 1) x)
  close : ∀ x, A (v (k - 1) x) (v 0 (R x))

variable {A : V → V → Prop} {k : ℕ} {R : X → X}

/-- Every fixed point of the return map gives a k-cycle. -/
def fixedCycle (D : Layout A k R) (hk : 3 ≤ k) (x : X)
    (hx : R x = x) : Cycle A k where
  vertex i := D.v i x
  length_ge := hk
  distinct i j hi hj h := (D.distinct i j x x hi hj h).1
  step i hi := D.step i x hi
  close := by simpa only [hx] using D.close x

/-- The two traversals of an orbit cycle. -/
def twiceVertex (D : Layout A k R) (x : X) (i : ℕ) : V :=
  if i < k then D.v i x else D.v (i - k) (R x)

/-- A nonfixed point of an involution gives a simple 2k-cycle. -/
def doubleCycle (D : Layout A k R) (hk : 3 ≤ k) (x : X)
    (hx : R x ≠ x) (hh : R (R x) = x) : Cycle A (2 * k) where
  vertex := twiceVertex D x
  length_ge := by omega
  distinct := by
    intro i j hi hj h
    by_cases h₁ : i < k
    · by_cases h₂ : j < k
      · simp only [twiceVertex, if_pos h₁, if_pos h₂] at h
        exact (D.distinct i j x x h₁ h₂ h).1
      · simp only [twiceVertex, if_pos h₁, if_neg h₂] at h
        have h' := D.distinct i (j-k) x (R x) h₁ (by omega) h
        exact False.elim (hx h'.2.symm)
    · by_cases h₂ : j < k
      · simp only [twiceVertex, if_neg h₁, if_pos h₂] at h
        have h' := D.distinct (i-k) j (R x) x (by omega) h₂ h
        exact False.elim (hx h'.2)
      · simp only [twiceVertex, if_neg h₁, if_neg h₂] at h
        have h' := (D.distinct (i-k) (j-k) (R x) (R x)
          (by omega) (by omega) h).1
        omega
  step := by
    intro i hi
    by_cases h₁ : i < k
    · by_cases h₂ : i + 1 < k
      · simpa only [twiceVertex, if_pos h₁, if_pos h₂] using D.step i x h₂
      · have hlast : i = k - 1 := by omega
        have hzero : i + 1 - k = 0 := by omega
        simp only [twiceVertex, if_pos h₁, if_neg h₂]
        rw [hzero, hlast]
        exact D.close x
    · have h₂ : ¬ i + 1 < k := by omega
      have hidx : i + 1 - k = (i - k) + 1 := by omega
      simpa only [twiceVertex, if_neg h₁, if_neg h₂, hidx] using
        D.step (i - k) (R x) (by omega)
  close := by
    have h₁ : ¬ 2 * k - 1 < k := by omega
    have h₂ : 0 < k := by omega
    have hidx : 2 * k - 1 - k = k - 1 := by omega
    simpa only [twiceVertex, if_neg h₁, if_pos h₂, hidx, hh] using D.close (R x)

/-- Different fixed labels give vertex-disjoint cycles. -/
theorem fixed_separate (D : Layout A k R) (hk : 3 ≤ k)
    (x y : X) (hx : R x = x) (hy : R y = y) (hxy : x ≠ y) :
    Separate (fixedCycle D hk x hx) (fixedCycle D hk y hy) := by
  intro i j hi hj h
  change D.v i x = D.v j y at h
  exact hxy (D.distinct i j x y hi hj h).2

/-- A fixed label and a two-element orbit give disjoint cycles. -/
theorem fixed_double_separate (D : Layout A k R) (hk : 3 ≤ k)
    (x y : X) (hx : R x = x) (hy : R y ≠ y) (hh : R (R y) = y)
    (hxy : x ≠ y) :
    Separate (fixedCycle D hk x hx) (doubleCycle D hk y hy hh) := by
  intro i j hi hj h
  change D.v i x = twiceVertex D y j at h
  by_cases hj' : j < k
  · simp only [twiceVertex, if_pos hj'] at h
    exact hxy (D.distinct i j x y hi hj' h).2
  · simp only [twiceVertex, if_neg hj'] at h
    have he := (D.distinct i (j-k) x (R y) hi (by omega) h).2
    apply hxy
    calc
      x = R x := hx.symm
      _ = R (R y) := congrArg R he
      _ = y := hh

/-- Two distinct two-element orbits give disjoint doubled cycles. -/
theorem double_separate (D : Layout A k R) (hk : 3 ≤ k)
    (x y : X) (hx : R x ≠ x) (hy : R y ≠ y)
    (hhx : R (R x) = x) (hhy : R (R y) = y)
    (hxy : x ≠ y) (hxy' : x ≠ R y) :
    Separate (doubleCycle D hk x hx hhx) (doubleCycle D hk y hy hhy) := by
  intro i j hi hj h
  change twiceVertex D x i = twiceVertex D y j at h
  by_cases h₁ : i < k
  · by_cases h₂ : j < k
    · simp only [twiceVertex, if_pos h₁, if_pos h₂] at h
      exact hxy (D.distinct i j x y h₁ h₂ h).2
    · simp only [twiceVertex, if_pos h₁, if_neg h₂] at h
      exact hxy' (D.distinct i (j-k) x (R y) h₁ (by omega) h).2
  · by_cases h₂ : j < k
    · simp only [twiceVertex, if_neg h₁, if_pos h₂] at h
      have he := (D.distinct (i-k) j (R x) y (by omega) h₂ h).2
      apply hxy'
      calc
        x = R (R x) := hhx.symm
        _ = R y := congrArg R he
    · simp only [twiceVertex, if_neg h₁, if_neg h₂] at h
      have he := (D.distinct (i-k) (j-k) (R x) (R y)
        (by omega) (by omega) h).2
      apply hxy
      calc
        x = R (R x) := hhx.symm
        _ = R (R y) := congrArg R he
        _ = y := hhy

/- Arithmetic reflection on Fin L. This avoids relying on a ZMod API. -/
def rv (L C x : ℕ) : ℕ := if x ≤ C then C - x else L + C - x

theorem rv_lt {L C x : ℕ} (hC : C < L) (hx : x < L) : rv L C x < L := by
  unfold rv
  split <;> omega

theorem rv_twice {L C x : ℕ} (hC : C < L) (hx : x < L) :
    rv L C (rv L C x) = x := by
  by_cases h : x ≤ C
  · have h' : C - x ≤ C := by omega
    simp only [rv, if_pos h, if_pos h']
    omega
  · have h' : ¬ L + C - x ≤ C := by omega
    simp only [rv, if_neg h, if_neg h']
    omega

def reflection {L : ℕ} (C : Fin L) (x : Fin L) : Fin L :=
  ⟨rv L C.val x.val, rv_lt C.isLt x.isLt⟩

theorem reflection_twice {L : ℕ} (C x : Fin L) :
    reflection C (reflection C x) = x := by
  apply Fin.ext
  exact rv_twice C.isLt x.isLt

theorem even_even_fixed {L : ℕ} (C : Fin L) (hL : 2 ≤ L)
    (he : L % 2 = 0) (hc : C.val % 2 = 0) :
    ∃ x y : Fin L, x ≠ y ∧ reflection C x = x ∧ reflection C y = y := by
  have hC := C.isLt
  let x : Fin L := ⟨C.val / 2, by omega⟩
  let y : Fin L := ⟨(L + C.val) / 2, by omega⟩
  refine ⟨x, y, ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg Fin.val h
    change C.val / 2 = (L + C.val) / 2 at h'
    omega
  · apply Fin.ext
    change rv L C.val (C.val / 2) = C.val / 2
    unfold rv
    split <;> omega
  · apply Fin.ext
    change rv L C.val ((L + C.val) / 2) = (L + C.val) / 2
    unfold rv
    split <;> omega

theorem even_odd_no_fixed {L : ℕ} (C : Fin L)
    (he : L % 2 = 0) (hc : C.val % 2 = 1) (x : Fin L) :
    reflection C x ≠ x := by
  intro h
  have h' := congrArg Fin.val h
  change rv L C.val x.val = x.val at h'
  have hx := x.isLt
  unfold rv at h'
  split at h' <;> omega

theorem odd_fixed {L : ℕ} (C : Fin L) (ho : L % 2 = 1) :
    ∃ x : Fin L, reflection C x = x := by
  have hC := C.isLt
  by_cases hc : C.val % 2 = 0
  · let x : Fin L := ⟨C.val / 2, by omega⟩
    refine ⟨x, ?_⟩
    apply Fin.ext
    change rv L C.val (C.val / 2) = C.val / 2
    unfold rv
    split <;> omega
  · let x : Fin L := ⟨(L + C.val) / 2, by omega⟩
    refine ⟨x, ?_⟩
    apply Fin.ext
    change rv L C.val ((L + C.val) / 2) = (L + C.val) / 2
    unfold rv
    split <;> omega

theorem odd_fixed_unique {L : ℕ} (C : Fin L) (ho : L % 2 = 1)
    (x y : Fin L) (hx : reflection C x = x) (hy : reflection C y = y) : x = y := by
  have hx' := congrArg Fin.val hx
  have hy' := congrArg Fin.val hy
  change rv L C.val x.val = x.val at hx'
  change rv L C.val y.val = y.val at hy'
  apply Fin.ext
  unfold rv at hx' hy'
  split at hx' <;> split at hy' <;> omega

/-- The even case of the conditional cycle theorem. The two layouts
have return constants of opposite parity, as in the paper proof. -/
theorem even_layout_pair {B : V → V → Prop} {L : ℕ} (C C' : Fin L)
    (D : Layout A k (reflection C)) (E : Layout B k (reflection C'))
    (hk : 3 ≤ k) (hL : 2 ≤ L) (he : L % 2 = 0)
    (hc : C.val % 2 = 0) (hc' : C'.val % 2 = 1) :
    (∃ c d : Cycle A k, Separate c d) ∧ Nonempty (Cycle B (2 * k)) := by
  obtain ⟨x, y, hxy, hx, hy⟩ := even_even_fixed C hL he hc
  let z : Fin L := ⟨0, by omega⟩
  exact ⟨⟨fixedCycle D hk x hx, fixedCycle D hk y hy,
    fixed_separate D hk x y hx hy hxy⟩,
    ⟨doubleCycle E hk z (even_odd_no_fixed C' he hc' z) (reflection_twice C' z)⟩⟩

/-- Odd return modulus: one k-cycle and a disjoint 2k-cycle.
No primality is needed for this *conditional* lifting lemma. -/
theorem odd_layout_pair {L : ℕ} (C : Fin L) (D : Layout A k (reflection C))
    (hk : 3 ≤ k) (hL : 3 ≤ L) (ho : L % 2 = 1) :
    ∃ c : Cycle A k, ∃ d : Cycle A (2*k), Separate c d := by
  obtain ⟨x, hx⟩ := odd_fixed C ho
  let y : Fin L := if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hxy : x ≠ y := by
    intro h
    have h' := congrArg Fin.val h
    by_cases h0 : x.val = 0
    · simp only [y, if_pos h0] at h'
      omega
    · simp only [y, if_neg h0] at h'
      exact h0 h'
  have hy : reflection C y ≠ y := by
    intro h
    exact hxy (odd_fixed_unique C ho x y hx h)
  exact ⟨fixedCycle D hk x hx, doubleCycle D hk y hy (reflection_twice C y),
    fixed_double_separate D hk x y hx hy (reflection_twice C y) hxy⟩

/-- Normalized odd reflection C=0: explicit packing of one k-cycle
and (L-1)/2 disjoint cycles of length 2k, all pairwise disjoint.
The arbitrary odd return constant is handled by odd_layout_packing below. -/
theorem normalized_odd_packing {L : ℕ} (hL : 3 ≤ L) (ho : L % 2 = 1)
    (D : Layout A k (reflection (⟨0, by omega⟩ : Fin L))) (hk : 3 ≤ k) :
    ∃ c : Cycle A k, ∃ ds : Fin (L/2) → Cycle A (2*k),
      (∀ i, Separate c (ds i)) ∧
      (∀ i j, i ≠ j → Separate (ds i) (ds j)) := by
  let C : Fin L := ⟨0, by omega⟩
  let z : Fin L := ⟨0, by omega⟩
  let rep (i : Fin (L/2)) : Fin L := ⟨i.val + 1, by have := i.isLt; omega⟩
  have hz : reflection C z = z := by
    apply Fin.ext
    change rv L 0 0 = 0
    simp [rv]
  have hrep (i : Fin (L/2)) : (reflection C (rep i)).val = L - (i.val+1) := by
    change rv L 0 (i.val+1) = L - (i.val+1)
    unfold rv
    split <;> omega
  have hnf (i : Fin (L/2)) : reflection C (rep i) ≠ rep i := by
    intro h
    have hh := congrArg Fin.val h
    rw [hrep i] at hh
    change L - (i.val + 1) = i.val + 1 at hh
    have hi := i.isLt
    omega
  have hzr (i : Fin (L/2)) : z ≠ rep i := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = i.val + 1 at hh
    omega
  have hrr (i j : Fin (L/2)) (h : i ≠ j) : rep i ≠ rep j := by
    intro he
    apply h
    apply Fin.ext
    have hh := congrArg Fin.val he
    change i.val + 1 = j.val + 1 at hh
    omega
  have hrr' (i j : Fin (L/2)) : rep i ≠ reflection C (rep j) := by
    intro h
    have hh := congrArg Fin.val h
    rw [hrep j] at hh
    change i.val + 1 = L - (j.val + 1) at hh
    have hi := i.isLt
    have hj := j.isLt
    omega
  refine ⟨fixedCycle D hk z hz,
    fun i => doubleCycle D hk (rep i) (hnf i) (reflection_twice C (rep i)), ?_, ?_⟩
  · intro i
    exact fixed_double_separate D hk z (rep i) hz (hnf i)
      (reflection_twice C (rep i)) (hzr i)
  · intro i j hij
    exact double_separate D hk (rep i) (rep j) (hnf i) (hnf j)
      (reflection_twice C (rep i)) (reflection_twice C (rep j)) (hrr i j hij) (hrr' i j)

/- Translate a general reflection about its fixed label to the normalized
reflection about zero. All arithmetic is in representatives 0,...,L-1. -/
def tv (L a x : ℕ) : ℕ := if a+x < L then a+x else a+x-L

theorem tv_lt {L a x : ℕ} (ha : a < L) (hx : x < L) : tv L a x < L := by
  unfold tv
  split <;> omega

def translate {L : ℕ} (a x : Fin L) : Fin L :=
  ⟨tv L a.val x.val, tv_lt a.isLt x.isLt⟩

theorem translate_inj {L : ℕ} (a : Fin L) : Function.Injective (translate a) := by
  intro x y h
  have h' := congrArg Fin.val h
  change tv L a.val x.val = tv L a.val y.val at h'
  have ha := a.isLt
  have hx := x.isLt
  have hy := y.isLt
  apply Fin.ext
  unfold tv at h'
  split_ifs at h' <;> omega

theorem translation_reflect {L : ℕ} (C a x : Fin L) (ha : reflection C a = a)
    (hL : 0 < L) :
    reflection C (translate a x) = translate a (reflection (⟨0, hL⟩ : Fin L) x) := by
  have ha' := congrArg Fin.val ha
  change rv L C.val a.val = a.val at ha'
  have hC := C.isLt
  have hA := a.isLt
  have hx := x.isLt
  apply Fin.ext
  change rv L C.val (tv L a.val x.val) = tv L a.val (rv L 0 x.val)
  unfold rv at ha'
  unfold rv tv
  split_ifs at ha' ⊢ <;> omega

/-- The complete conditional packing for any odd return modulus L >= 3. -/
theorem odd_layout_packing {L : ℕ} (C : Fin L)
    (D : Layout A k (reflection C)) (hk : 3 ≤ k)
    (hL : 3 ≤ L) (ho : L % 2 = 1) :
    ∃ c : Cycle A k, ∃ ds : Fin (L/2) → Cycle A (2*k),
      (∀ i, Separate c (ds i)) ∧
      (∀ i j, i ≠ j → Separate (ds i) (ds j)) := by
  obtain ⟨a, ha⟩ := odd_fixed C ho
  have hpos : 0 < L := by omega
  let E : Layout A k (reflection (⟨0, hpos⟩ : Fin L)) := {
    v := fun i x => D.v i (translate a x)
    distinct := by
      intro i j x y hi hj h
      obtain ⟨hij, hxy⟩ := D.distinct i j (translate a x) (translate a y) hi hj h
      exact ⟨hij, translate_inj a hxy⟩
    step := fun i x hi => D.step i (translate a x) hi
    close := by
      intro x
      have h := D.close (translate a x)
      rw [translation_reflect C a x ha hpos] at h
      exact h
  }
  exact normalized_odd_packing hL ho E hk

/- Basic graph-theoretic algebra: no assumed orbit layout here. -/
theorem columnShift_symmetry {s : V ≃ V} {B : V → V → Prop}
    (ha : ∀ i j, A i j ↔ A j i) (hb : ∀ i j, B i j ↔ B j i)
    (h : ∀ i j, B i j ↔ A i (s j)) (i j : V) :
    A (s i) (s.symm j) ↔ A i j := by
  calc
    A (s i) (s.symm j) ↔ A (s.symm j) (s i) := ha _ _
    _ ↔ B (s.symm j) i := (h _ _).symm
    _ ↔ B i (s.symm j) := hb _ _
    _ ↔ A i (s (s.symm j)) := h _ _
    _ ↔ A i j := by rw [s.apply_symm_apply]

/-! Exact target statements. These are definitions, NOT proved theorems. -/

def Simple (A : V → V → Prop) : Prop :=
  (∀ x, ¬ A x x) ∧ (∀ x y, A x y ↔ A y x)

def Connected (A : V → V → Prop) : Prop :=
  ∀ x y, ∃ n : ℕ, ∃ f : ℕ → V,
    f 0 = x ∧ f n = y ∧ ∀ i, i < n → A (f i) (f (i+1))

def Iso {W : Type*} (A : V → V → Prop) (B : W → W → Prop) : Prop :=
  ∃ e : V ≃ W, ∀ x y, A x y ↔ B (e x) (e y)

def CDC (A : V → V → Prop) (u v : V × Bool) : Prop :=
  u.2 ≠ v.2 ∧ A u.1 v.1

def Asymmetric (A : V → V → Prop) : Prop :=
  ∀ e : V ≃ V, (∀ x y, A x y ↔ A (e x) (e y)) → ∀ x, e x = x

/-- For an asymmetric graph, the expected automorphisms of its CDC
are exactly identity and the simultaneous layer swap. -/
def UnstableAsymmetric (A : V → V → Prop) : Prop :=
  Asymmetric A ∧ ∃ e : (V × Bool) ≃ (V × Bool),
    (∀ x y, CDC A x y ↔ CDC A (e x) (e y)) ∧
    (∃ x, e x ≠ x) ∧ (∃ x, e x ≠ (x.1, !x.2))

def HasTwo (A : V → V → Prop) (k : ℕ) : Prop :=
  ∃ c d : Cycle A k, Separate c d

def HasMixed (A : V → V → Prop) (k : ℕ) : Prop :=
  ∃ c : Cycle A k, ∃ d : Cycle A (2*k), Separate c d

/-- Mizzi v4 first conjecture, with finite vertex sets relabelled Fin n. -/
def Original1 : Prop :=
  ∀ (n : ℕ) (A B : Fin n → Fin n → Prop),
    Simple A → Simple B → Connected A → Connected B →
    ¬ Iso A B → Iso (CDC A) (CDC B) →
    ∃ k : ℕ, 3 ≤ k ∧ k % 2 = 1 ∧
      ((HasTwo A k ∧ Nonempty (Cycle B (2*k))) ∨
       (HasTwo B k ∧ Nonempty (Cycle A (2*k))))

/-- Mizzi v4 second conjecture (does not require disjointness). -/
def Original2 : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → Prop),
    Simple A → Connected A → UnstableAsymmetric A →
    ∃ k : ℕ, 3 ≤ k ∧ k % 2 = 1 ∧
      Nonempty (Cycle A k) ∧ Nonempty (Cycle A (2*k))

/-- Stronger conclusion claimed by the paper proof. -/
def Strengthened2 : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → Prop),
    Simple A → Connected A → UnstableAsymmetric A →
    ∃ k : ℕ, 3 ≤ k ∧ k % 2 = 1 ∧ HasMixed A k

-- No assumptions of Original1/Original2/Strengthened2 are added as axioms.
#print axioms fixedCycle
#print axioms doubleCycle
#print axioms even_layout_pair
#print axioms odd_layout_pair
#print axioms normalized_odd_packing
#print axioms odd_layout_packing
#print axioms columnShift_symmetry

end MizziCore

namespace MizziCore

section Bridge
variable {V : Type*} {A : V → V → Prop}

/-- The inverse-pair relation extracted from a two-fold automorphism. -/
def Twisted (A : V → V → Prop) (s : V ≃ V) : Prop :=
  ∀ x y, A (s x) (s.symm y) ↔ A x y

theorem twisted_shift {s : V ≃ V} (h : Twisted A s) (x y : V) :
    A (s x) y ↔ A x (s y) := by
  simpa only [s.symm_apply_apply] using h x (s y)

theorem inverse_pair_from_tf (a b : V ≃ V)
    (hs : ∀ x y, A x y ↔ A y x)
    (h : ∀ x y, A (a x) (b y) ↔ A x y) :
    Twisted A (b.symm.trans a) := by
  intro x y
  change A (a (b.symm x)) (b (a.symm y)) ↔ A x y
  calc
    A (a (b.symm x)) (b (a.symm y)) ↔ A (b.symm x) (a.symm y) := h _ _
    _ ↔ A (a.symm y) (b.symm x) := hs _ _
    _ ↔ A (a (a.symm y)) (b (b.symm x)) := (h _ _).symm
    _ ↔ A y x := by rw [a.apply_symm_apply, b.apply_symm_apply]
    _ ↔ A x y := hs _ _

theorem inverse_pair_moves (a b : V ≃ V) (hab : a ≠ b) :
    ∃ x, (b.symm.trans a) x ≠ x := by
  by_contra h
  push_neg at h
  apply hab
  apply Equiv.ext
  intro x
  have hh := h (b x)
  change a (b.symm (b x)) = b x at hh
  simpa only [b.symm_apply_apply] using hh

theorem asymmetric_tf_distinct (ha : Asymmetric A) (a b : V ≃ V)
    (h : ∀ x y, A (a x) (b y) ↔ A x y)
    (hm : (∃ x, a x ≠ x) ∨ (∃ x, b x ≠ x)) : a ≠ b := by
  intro hab
  subst b
  have hh := ha a (fun x y => (h x y).symm)
  rcases hm with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact hx (hh x)
  · exact hx (hh x)

theorem asymmetric_no_twisted_involution (ha : Asymmetric A) (s : V ≃ V)
    (h : Twisted A s) (hss : ∀ x, s (s x) = x) : ∀ x, s x = x := by
  have hi (x : V) : s.symm x = s x := by
    apply s.injective
    rw [s.apply_symm_apply, hss]
  apply ha s
  intro x y
  have hh := h x y
  rw [hi y] at hh
  exact hh.symm

/-- A color constant along permutation orbits. Shift precisely the true class. -/
def coloredShift (s : V ≃ V) (color : V → Bool)
    (hc : ∀ x, color (s x) = color x) : V ≃ V where
  toFun x := if color x = true then s x else x
  invFun x := if color x = true then s.symm x else x
  left_inv := by
    intro x
    by_cases hx : color x = true
    · have hx' : color (s x) = true := (hc x).trans hx
      simp [hx, hx']
    · simp [hx]
  right_inv := by
    intro x
    by_cases hx : color x = true
    · have hh := hc (s.symm x)
      rw [s.apply_symm_apply] at hh
      have hx' : color (s.symm x) = true := hh.symm.trans hx
      simp [hx, hx']
    · simp [hx]

/-- Coloring is required only on edges between moved vertices.
There is no assumption of a uniform orbit size, nor a numerical search. -/
def OrbitColor (A : V → V → Prop) (s : V ≃ V) (color : V → Bool) : Prop :=
  (∀ x, color (s x) = color x) ∧
  (∀ x y, A x y → s x ≠ x → s y ≠ y → color x ≠ color y)

theorem colored_column_iso {s : V ≃ V} (h : Twisted A s)
    (color : V → Bool) (hc : ∀ x, color (s x) = color x)
    (he : ∀ x y, A x y → s x ≠ x → s y ≠ y → color x ≠ color y)
    (x y : V) :
    A (coloredShift s color hc x) (coloredShift s color hc y) ↔ A x (s y) := by
  change A (if color x = true then s x else x)
    (if color y = true then s y else y) ↔ A x (s y)
  have hm (z : V) (hz : s z ≠ z) : s (s z) ≠ s z :=
    fun hh => hz (s.injective hh)
  by_cases hx : color x = true
  · by_cases hy : color y = true
    · simp only [if_pos hx, if_pos hy]
      by_cases hfx : s x = x
      · rw [hfx]
      by_cases hfy : s y = y
      · simpa only [hfy] using twisted_shift h x y
      have h1 : ¬ A (s x) (s y) := by
        intro hh
        exact he _ _ hh (hm x hfx) (hm y hfy) (by rw [hc x, hc y, hx, hy])
      have h2 : ¬ A x (s y) := by
        intro hh
        exact he _ _ hh hfx (hm y hfy) (by rw [hc y, hx, hy])
      exact ⟨fun hh => False.elim (h1 hh), fun hh => False.elim (h2 hh)⟩
    · simp only [if_pos hx, if_neg hy]
      exact twisted_shift h x y
  · by_cases hy : color y = true
    · simp only [if_neg hx, if_pos hy]
    · simp only [if_neg hx, if_neg hy]
      by_cases hfy : s y = y
      · rw [hfy]
      by_cases hfx : s x = x
      · have hh := twisted_shift h x y
        simpa only [hfx] using hh
      have hxf : color x = false := by
        cases hh : color x <;> simp_all
      have hyf : color y = false := by
        cases hh : color y <;> simp_all
      have h1 : ¬ A x y := by
        intro hh
        exact he _ _ hh hfx hfy (by rw [hxf, hyf])
      have h2 : ¬ A x (s y) := by
        intro hh
        exact he _ _ hh hfx (hm y hfy) (by rw [hc y, hxf, hyf])
      exact ⟨fun hh => False.elim (h1 hh), fun hh => False.elim (h2 hh)⟩

/-- First conjecture: a column shift which yields a nonisomorphic graph
cannot admit the orbit coloring used in the paper proof. -/
theorem noniso_forbids_orbit_color {B : V → V → Prop} {s : V ≃ V}
    (h : Twisted A s) (hB : ∀ x y, B x y ↔ A x (s y))
    (hn : ¬ Iso B A) : ¬ ∃ c, OrbitColor A s c := by
  rintro ⟨c, hc, he⟩
  apply hn
  refine ⟨coloredShift s c hc, ?_⟩
  intro x y
  exact (hB x y).trans (colored_column_iso h c hc he x y).symm

/-- Asymmetry forbids an orbit coloring for any nontrivial inverse pair.
Both complementary colorings give isomorphisms from the same shifted
relation; composing them produces a forbidden ordinary automorphism. -/
theorem asymmetric_forbids_orbit_color {s : V ≃ V}
    (ha : Asymmetric A) (h : Twisted A s) (hm : ∃ z, s z ≠ z) :
    ¬ ∃ c, OrbitColor A s c := by
  rintro ⟨c, hc, he⟩
  let d : V → Bool := fun x => !(c x)
  have hd : ∀ x, d (s x) = d x := by
    intro x
    change (!(c (s x))) = !(c x)
    rw [hc x]
  have hde : ∀ x y, A x y → s x ≠ x → s y ≠ y → d x ≠ d y := by
    intro x y hxy hx hy hEq
    apply he x y hxy hx hy
    change (!(c x)) = !(c y) at hEq
    cases hcx : c x <;> cases hcy : c y <;> simp_all
  let f := coloredShift s c hc
  let g := coloredShift s d hd
  let e := f.symm.trans g
  have hfg (x y : V) : A (f x) (f y) ↔ A (g x) (g y) :=
    (colored_column_iso h c hc he x y).trans
      (colored_column_iso h d hd hde x y).symm
  have hAuto : ∀ x y, A x y ↔ A (e x) (e y) := by
    intro x y
    have hh := hfg (f.symm x) (f.symm y)
    simp only [f.apply_symm_apply] at hh
    exact hh
  obtain ⟨z, hz⟩ := hm
  have hfix := ha e hAuto (f z)
  change g (f.symm (f z)) = f z at hfix
  rw [f.symm_apply_apply] at hfix
  change (if d z = true then s z else z) = (if c z = true then s z else z) at hfix
  cases hzcolor : c z with
  | false =>
      have hh : s z = z := by simpa [d, hzcolor] using hfix
      exact hz hh
  | true =>
      have hh : z = s z := by simpa [d, hzcolor] using hfix
      exact hz hh.symm

end Bridge

section LiftingBridge
variable {V : Type*} {A : V → V → Prop} {L : ℕ}

/-- Composition identities on residues, using the audited Fin reflection. -/
theorem reflection_reflection_translate (c d x : Fin L) :
    reflection c (reflection d x) = translate (reflection c d) x := by
  have hc := c.isLt
  have hd := d.isLt
  have hx := x.isLt
  apply Fin.ext
  change rv L c.val (rv L d.val x.val) = tv L (rv L c.val d.val) x.val
  unfold rv tv
  split_ifs <;> omega

theorem reflection_translate_reflection (c d x : Fin L) :
    reflection c (translate d x) = reflection (reflection c d) x := by
  have hc := c.isLt
  have hd := d.isLt
  have hx := x.isLt
  apply Fin.ext
  change rv L c.val (tv L d.val x.val) = rv L (rv L c.val d.val) x.val
  unfold rv tv
  split_ifs <;> omega

def pathCenter (base : Fin L) (c : ℕ → Fin L) : ℕ → Fin L
  | 0 => base
  | i+1 => reflection (c i) (pathCenter base c i)

def pathLabel (base : Fin L) (c : ℕ → Fin L) (i : ℕ) (x : Fin L) : Fin L :=
  if i % 2 = 0 then translate (pathCenter base c i) x
  else reflection (pathCenter base c i) x

theorem pathLabel_zero (base : Fin L) (hb : base.val = 0)
    (c : ℕ → Fin L) (x : Fin L) : pathLabel base c 0 x = x := by
  apply Fin.ext
  change tv L base.val x.val = x.val
  have hx := x.isLt
  simp [tv, hb, hx]

theorem pathLabel_step (base : Fin L) (c : ℕ → Fin L) (i : ℕ) (x : Fin L) :
    pathLabel base c (i+1) x = reflection (c i) (pathLabel base c i x) := by
  by_cases hi : i % 2 = 0
  · have hj : (i+1) % 2 ≠ 0 := by omega
    simp only [pathLabel, if_pos hi, if_neg hj, pathCenter]
    exact (reflection_translate_reflection _ _ _).symm
  · have hj : (i+1) % 2 = 0 := by omega
    simp only [pathLabel, if_neg hi, if_pos hj, pathCenter]
    exact (reflection_reflection_translate _ _ _).symm

theorem pathLabel_injective (base : Fin L) (c : ℕ → Fin L) (i : ℕ) :
    Function.Injective (pathLabel base c i) := by
  intro x y h
  by_cases hi : i % 2 = 0
  · simp only [pathLabel, if_pos hi] at h
    exact translate_inj _ h
  · simp only [pathLabel, if_neg hi] at h
    have hh := congrArg (reflection (pathCenter base c i)) h
    simpa only [reflection_twice] using hh

/-- Each step chooses a vertex in the next block with the correct residue.
This abstracts the elementary choice of a lift when block sizes differ. -/
structure BlockData (A : V → V → Prop) (k : ℕ) (c : ℕ → Fin L) where
  block : ℕ → V → Prop
  residue : V → Fin L
  start : Fin L → V
  start_mem : ∀ x, block 0 (start x)
  start_residue : ∀ x, residue (start x) = x
  disjoint : ∀ i j v, i < k → j < k → block i v → block j v → i = j
  next : ℕ → V → V
  next_mem : ∀ i v, i+1 < k → block i v → block (i+1) (next i v)
  next_edge : ∀ i v, i+1 < k → block i v → A v (next i v)
  next_residue : ∀ i v, i+1 < k → block i v →
    residue (next i v) = reflection (c i) (residue v)
  last_edge : ∀ v, block (k-1) v → A v (start (reflection (c (k-1)) (residue v)))

def blockWalk {k : ℕ} {c : ℕ → Fin L} (D : BlockData A k c) (x : Fin L) : ℕ → V
  | 0 => D.start x
  | i+1 => D.next i (blockWalk D x i)

theorem blockWalk_mem {k : ℕ} {c : ℕ → Fin L} (D : BlockData A k c) (x : Fin L)
    (i : ℕ) (hi : i < k) : D.block i (blockWalk D x i) := by
  induction i with
  | zero => exact D.start_mem x
  | succ i ih => exact D.next_mem i _ hi (ih (by omega))

theorem blockWalk_residue {k : ℕ} {c : ℕ → Fin L} (D : BlockData A k c)
    (base : Fin L) (hb : base.val = 0) (x : Fin L) (i : ℕ) (hi : i < k) :
    D.residue (blockWalk D x i) = pathLabel base c i x := by
  induction i with
  | zero => rw [pathLabel_zero base hb]; exact D.start_residue x
  | succ i ih =>
      change D.residue (D.next i (blockWalk D x i)) = pathLabel base c (i+1) x
      rw [D.next_residue i _ hi (blockWalk_mem D x i (by omega)), ih (by omega),
        pathLabel_step]

/-- The layout is now constructed rather than hypothesized. -/
def layoutFromBlocks {k : ℕ} {c : ℕ → Fin L} (D : BlockData A k c)
    (base : Fin L) (hb : base.val = 0) (hk : 3 ≤ k) (ho : k % 2 = 1) :
    Layout A k (reflection (pathCenter base c k)) where
  v i x := blockWalk D x i
  distinct := by
    intro i j x y hi hj h
    have hm := blockWalk_mem D x i hi
    have hn := blockWalk_mem D y j hj
    rw [← h] at hn
    have hij := D.disjoint i j _ hi hj hm hn
    subst j
    have he := congrArg D.residue h
    rw [blockWalk_residue D base hb x i hi, blockWalk_residue D base hb y i hi] at he
    exact ⟨rfl, pathLabel_injective base c i he⟩
  step i x hi := D.next_edge i _ hi (blockWalk_mem D x i (by omega))
  close := by
    intro x
    have hm := blockWalk_mem D x (k-1) (by omega)
    have he := D.last_edge _ hm
    rw [blockWalk_residue D base hb x (k-1) (by omega), ← pathLabel_step,
      show k-1+1 = k by omega] at he
    have hh : pathLabel base c k x = reflection (pathCenter base c k) x := by
      simp [pathLabel, show k % 2 ≠ 0 by omega]
    rw [hh] at he
    exact he

theorem odd_packing_from_blocks {k : ℕ} {c : ℕ → Fin L} (D : BlockData A k c)
    (hk : 3 ≤ k) (ho : k % 2 = 1) (hL : 3 ≤ L) (hLo : L % 2 = 1) :
    ∃ c0 : Cycle A k, ∃ ds : Fin (L/2) → Cycle A (2*k),
      (∀ i, Separate c0 (ds i)) ∧ (∀ i j, i ≠ j → Separate (ds i) (ds j)) := by
  let base : Fin L := ⟨0, by omega⟩
  exact odd_layout_packing (pathCenter base c k) (layoutFromBlocks D base rfl hk ho) hk hL hLo

/-- For even modulus, subtracting one from each edge constant reverses
its parity. The return constants then have opposite parity for odd k. -/
theorem pathCenter_parity {c d : ℕ → Fin L} (base : Fin L)
    (he : L % 2 = 0) (hcd : ∀ i, ((c i).val + (d i).val) % 2 = 1) (i : ℕ) :
    ((pathCenter base c i).val + (pathCenter base d i).val) % 2 = i % 2 := by
  induction i with
  | zero => change (base.val + base.val) % 2 = 0; omega
  | succ i ih =>
      change (rv L (c i).val (pathCenter base c i).val +
        rv L (d i).val (pathCenter base d i).val) % 2 = (i+1) % 2
      have hc := (c i).isLt
      have hd := (d i).isLt
      have ha := (pathCenter base c i).isLt
      have hb := (pathCenter base d i).isLt
      have hh := hcd i
      unfold rv
      split_ifs <;> omega

theorem even_pair_from_blocks {B : V → V → Prop} {k : ℕ} {c d : ℕ → Fin L}
    (D : BlockData A k c) (E : BlockData B k d)
    (hk : 3 ≤ k) (ho : k % 2 = 1) (hL : 2 ≤ L) (he : L % 2 = 0)
    (hcd : ∀ i, ((c i).val + (d i).val) % 2 = 1) :
    (HasTwo A k ∧ Nonempty (Cycle B (2*k))) ∨
    (HasTwo B k ∧ Nonempty (Cycle A (2*k))) := by
  let base : Fin L := ⟨0, by omega⟩
  have hpar := pathCenter_parity base he hcd k
  let C := pathCenter base c k
  let C' := pathCenter base d k
  change (C.val + C'.val) % 2 = k % 2 at hpar
  have hD := layoutFromBlocks D base rfl hk ho
  have hE := layoutFromBlocks E base rfl hk ho
  by_cases hh : C.val % 2 = 0
  · exact Or.inl (even_layout_pair C C' hD hE hk hL he hh (by omega))
  · exact Or.inr (even_layout_pair C' C hE hD hk hL he (by omega) (by omega))

end LiftingBridge

#print axioms inverse_pair_from_tf
#print axioms inverse_pair_moves
#print axioms asymmetric_tf_distinct
#print axioms asymmetric_no_twisted_involution
#print axioms colored_column_iso
#print axioms noniso_forbids_orbit_color
#print axioms asymmetric_forbids_orbit_color
#print axioms layoutFromBlocks
#print axioms odd_packing_from_blocks
#print axioms even_pair_from_blocks

end MizziCore

namespace MizziCore

section Layers
variable {V W : Type*} {A : V → V → Prop} {B : W → W → Prop}

/-- Restrict a layer-preserving equivalence to a single layer. -/
def layerEquiv (e : (V × Bool) ≃ (W × Bool))
    (h : ∀ z, (e z).2 = z.2) (b : Bool) : V ≃ W where
  toFun x := (e (x,b)).1
  invFun y := (e.symm (y,b)).1
  left_inv := by
    intro x
    have he : e (x,b) = ((e (x,b)).1,b) := Prod.ext rfl (h (x,b))
    change (e.symm ((e (x,b)).1,b)).1 = x
    rw [← he, e.symm_apply_apply]
  right_inv := by
    intro y
    have hi := h (e.symm (y,b))
    rw [e.apply_symm_apply] at hi
    have he : e.symm (y,b) = ((e.symm (y,b)).1,b) := Prod.ext rfl hi.symm
    change (e ((e.symm (y,b)).1,b)).1 = y
    rw [← he, e.apply_symm_apply]

theorem layer_preserving_tf (e : (V × Bool) ≃ (W × Bool))
    (h : ∀ z, (e z).2 = z.2)
    (he : ∀ x y, CDC A x y ↔ CDC B (e x) (e y)) :
    ∃ f g : V ≃ W, ∀ x y, A x y ↔ B (f x) (g y) := by
  refine ⟨layerEquiv e h false, layerEquiv e h true, ?_⟩
  intro x y
  have hh := he (x,false) (y,true)
  simpa [CDC, layerEquiv, h] using hh

theorem column_from_tf (f g : V ≃ W)
    (h : ∀ x y, A x y ↔ B (f x) (g y)) (x y : V) :
    B (f x) (f y) ↔ A x ((f.trans g.symm) y) := by
  change B (f x) (f y) ↔ A x (g.symm (f y))
  have hh := h x (g.symm (f y))
  rw [g.apply_symm_apply] at hh
  exact hh.symm

/-- Any nonidentity layer-preserving self-equivalence moves a vertex on
at least one of its restricted layers. -/
theorem layer_moves (e : (V × Bool) ≃ (V × Bool))
    (h : ∀ z, (e z).2 = z.2) (hm : ∃ z, e z ≠ z) :
    (∃ x, layerEquiv e h false x ≠ x) ∨
    (∃ x, layerEquiv e h true x ≠ x) := by
  obtain ⟨⟨x,b⟩, hx⟩ := hm
  have hfst : (e (x,b)).1 ≠ x := by
    intro hh
    exact hx (Prod.ext hh (h (x,b)))
  cases b with
  | false => exact Or.inl ⟨x, hfst⟩
  | true => exact Or.inr ⟨x, hfst⟩

/-- Full group-algebra step from an unexpected layer-preserving CDC
automorphism to a nontrivial inverse pair and its coloring obstruction. -/
theorem layer_preserving_asymmetric_obstruction (ha : Asymmetric A)
    (hs : ∀ x y, A x y ↔ A y x)
    (e : (V × Bool) ≃ (V × Bool)) (h : ∀ z, (e z).2 = z.2)
    (he : ∀ x y, CDC A x y ↔ CDC A (e x) (e y)) (hm : ∃ z, e z ≠ z) :
    ∃ s : V ≃ V, Twisted A s ∧ (∃ x, s x ≠ x) ∧ ¬ ∃ c, OrbitColor A s c := by
  let f := layerEquiv e h false
  let g := layerEquiv e h true
  have hfg : ∀ x y, A (f x) (g y) ↔ A x y := by
    intro x y
    have hh := he (x,false) (y,true)
    have hh' : A x y ↔ A (f x) (g y) := by
      simpa [CDC, f, g, layerEquiv, h] using hh
    exact hh'.symm
  have hne := asymmetric_tf_distinct ha f g hfg (layer_moves e h hm)
  have ht := inverse_pair_from_tf f g hs hfg
  have hmv := inverse_pair_moves f g hne
  exact ⟨g.symm.trans f, ht, hmv, asymmetric_forbids_orbit_color ha ht hmv⟩

end Layers

#print axioms layer_preserving_tf
#print axioms column_from_tf
#print axioms layer_moves
#print axioms layer_preserving_asymmetric_obstruction

end MizziCore

namespace MizziCore

section CoverNormalization
variable {V W : Type*} {A : V → V → Prop} {B : W → W → Prop}

/-- Swapping both layers of the canonical double cover is an involution. -/
def coverFlip (W : Type*) : (W × Bool) ≃ (W × Bool) where
  toFun z := (z.1, !z.2)
  invFun z := (z.1, !z.2)
  left_inv := by rintro ⟨x,b⟩; cases b <;> rfl
  right_inv := by rintro ⟨x,b⟩; cases b <;> rfl

theorem coverFlip_adj (x y : W × Bool) :
    CDC B (coverFlip W x) (coverFlip W y) ↔ CDC B x y := by
  rcases x with ⟨x,b⟩
  rcases y with ⟨y,c⟩
  cases b <;> cases c <;> simp [CDC, coverFlip]

/-- Isolated truth-table lemma. No graph-level hypotheses are simplified. -/
private theorem bool_layer_agreement (b c u v : Bool) :
    b ≠ c → u ≠ v → ((u = b) ↔ (v = c)) := by
  cases b <;> cases c <;> cases u <;> cases v <;> decide

/-- Two distinct Boolean values are complements. -/
private theorem bool_layer_complement (b c : Bool) : c ≠ b → c = !b := by
  cases b <;> cases c <;> decide

/-- For any edge, an adjacency-preserving cover map either preserves both
layers or reverses both layers at its endpoints. -/
theorem layer_agree_edge (e : (V × Bool) ≃ (W × Bool))
    (he : ∀ x y, CDC A x y ↔ CDC B (e x) (e y))
    {x y : V × Bool} (hxy : CDC A x y) :
    ((e x).2 = x.2) ↔ ((e y).2 = y.2) := by
  exact bool_layer_agreement x.2 y.2 (e x).2 (e y).2
    hxy.1 ((he x y).mp hxy).1

/-- The same choice propagates along an arbitrary finite walk. -/
theorem layer_agree_walk (e : (V × Bool) ≃ (W × Bool))
    (he : ∀ x y, CDC A x y ↔ CDC B (e x) (e y))
    (f : ℕ → V × Bool) (n : ℕ)
    (hf : ∀ i, i < n → CDC A (f i) (f (i+1))) :
    ((e (f 0)).2 = (f 0).2) ↔ ((e (f n)).2 = (f n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (fun i hi => hf i (by omega))
    have hlast := layer_agree_edge e he (hf n (by omega))
    exact hprev.trans hlast

/-- Connectedness removes the need to assume that a cover isomorphism
preserves the two layers; a global flip suffices. -/
theorem connected_cover_layer_choice (e : (V × Bool) ≃ (W × Bool))
    (hc : Connected (CDC A))
    (he : ∀ x y, CDC A x y ↔ CDC B (e x) (e y)) :
    (∀ z, (e z).2 = z.2) ∨ (∀ z, (e z).2 = !z.2) := by
  classical
  by_cases h : ∀ z, (e z).2 = z.2
  · exact Or.inl h
  · push_neg at h
    obtain ⟨x,hx⟩ := h
    right
    intro y
    obtain ⟨n,f,hf0,hfn,hf⟩ := hc x y
    have hh := layer_agree_walk e he f n hf
    rw [hf0,hfn] at hh
    have hy : (e y).2 ≠ y.2 := fun hye => hx (hh.mpr hye)
    exact bool_layer_complement y.2 (e y).2 hy

/-- First conjecture: derive the TF pair without assuming layer preservation. -/
theorem connected_cover_tf (hc : Connected (CDC A))
    (hi : Iso (CDC A) (CDC B)) :
    ∃ f g : V ≃ W, ∀ x y, A x y ↔ B (f x) (g y) := by
  obtain ⟨e,he⟩ := hi
  rcases connected_cover_layer_choice e hc he with h | h
  · exact layer_preserving_tf e h he
  · let d := e.trans (coverFlip W)
    have hd : ∀ z, (d z).2 = z.2 := by
      intro z
      change (!(e z).2) = z.2
      rw [h z]
      cases z.2 <;> rfl
    have hadj : ∀ x y, CDC A x y ↔ CDC B (d x) (d y) := by
      intro x y
      exact (he x y).trans (coverFlip_adj (B := B) (e x) (e y)).symm
    exact layer_preserving_tf d hd hadj

/-- Second conjecture: an unexpected automorphism of a connected CDC gives
an inverse pair with a coloring obstruction, with no layer hypothesis. -/
theorem connected_cover_asymmetric_obstruction
    (hs : Simple A) (hc : Connected (CDC A)) (hu : UnstableAsymmetric A) :
    ∃ s : V ≃ V, Twisted A s ∧ (∃ x, s x ≠ x) ∧ ¬ ∃ c, OrbitColor A s c := by
  obtain ⟨ha,e,he,hm,hf⟩ := hu
  rcases connected_cover_layer_choice e hc he with h | h
  · exact layer_preserving_asymmetric_obstruction ha hs.2 e h he hm
  · let d := e.trans (coverFlip V)
    have hd : ∀ z, (d z).2 = z.2 := by
      intro z
      change (!(e z).2) = z.2
      rw [h z]
      cases z.2 <;> rfl
    have hadj : ∀ x y, CDC A x y ↔ CDC A (d x) (d y) := by
      intro x y
      exact (he x y).trans (coverFlip_adj (B := A) (e x) (e y)).symm
    obtain ⟨x,hx⟩ := hf
    have hdm : d x ≠ x := by
      intro hdx
      apply hx
      have hh := congrArg (coverFlip V) hdx
      change coverFlip V (coverFlip V (e x)) = coverFlip V x at hh
      have hflip (z : V × Bool) : coverFlip V (coverFlip V z) = z := by
        rcases z with ⟨v,b⟩
        cases b <;> rfl
      rw [hflip] at hh
      exact hh
    exact layer_preserving_asymmetric_obstruction ha hs.2 d hd hadj ⟨x,hdm⟩

end CoverNormalization

#print axioms coverFlip_adj
#print axioms layer_agree_edge
#print axioms layer_agree_walk
#print axioms connected_cover_layer_choice
#print axioms connected_cover_tf
#print axioms connected_cover_asymmetric_obstruction

end MizziCore

namespace MizziCore

section PermutationReduction
variable {V : Type*} {A B : V → V → Prop}

/-- The inverse-pair condition is equivalent to moving a power across an edge. -/
theorem twisted_iff_shift (s : Equiv.Perm V) : Twisted A s ↔
    ∀ x y, A (s x) y ↔ A x (s y) := by
  constructor
  · exact fun h => twisted_shift h
  · intro h x y
    simpa only [s.apply_symm_apply] using h x (s.symm y)

/-- All natural powers of an inverse-pair permutation remain inverse pairs. -/
theorem twisted_pow {s : Equiv.Perm V} (h : Twisted A s) (n : ℕ) :
    Twisted A (s ^ n) := by
  apply (twisted_iff_shift _).2
  induction n with
  | zero => simp
  | succ n ih =>
    intro x y
    calc
      A ((s ^ (n+1)) x) y ↔ A ((s ^ n) x) (s y) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact twisted_shift h _ _
      _ ↔ A x ((s ^ n) (s y)) := ih _ _
      _ ↔ A x ((s ^ (n+1)) y) := by rw [pow_succ, Equiv.Perm.mul_apply]

/-- A nontrivial inverse pair on an asymmetric graph cannot have even order. -/
theorem asymmetric_twisted_order_odd [Finite V] {s : Equiv.Perm V}
    (ha : Asymmetric A) (h : Twisted A s) : orderOf s % 2 = 1 := by
  classical
  have hp : 0 < orderOf s := orderOf_pos s
  by_contra hn
  have hd : 2 ∣ orderOf s := ⟨orderOf s / 2, by omega⟩
  let t : Equiv.Perm V := s ^ (orderOf s / 2)
  have ht : orderOf t = 2 := orderOf_pow_orderOf_div (by omega) hd
  have ht2 : t ^ 2 = 1 := (orderOf_dvd_iff_pow_eq_one).1 (by simp [ht])
  have hi : ∀ x, t (t x) = x := by
    intro x
    have hx := congrArg (fun e : Equiv.Perm V => e x) ht2
    simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using hx
  have hfix := asymmetric_no_twisted_involution ha t (twisted_pow h _) hi
  have hunit : t = 1 := by
    apply Equiv.ext
    intro x
    exact hfix x
  rw [hunit, orderOf_one] at ht
  omega

/-- A nontrivial inverse pair contains an inverse pair of odd prime order.
No prime-order assumption is inserted into the target theorem. -/
theorem asymmetric_twisted_prime [Finite V] {s : Equiv.Perm V}
    (ha : Asymmetric A) (h : Twisted A s) (hm : ∃ x, s x ≠ x) :
    ∃ (p : ℕ) (t : Equiv.Perm V), p.Prime ∧ p % 2 = 1 ∧
      orderOf t = p ∧ Twisted A t ∧ (∃ x, t x ≠ x) := by
  classical
  have hp : 0 < orderOf s := orderOf_pos s
  have ho := asymmetric_twisted_order_odd ha h
  have hn : orderOf s ≠ 1 := by
    intro hh
    obtain ⟨x,hx⟩ := hm
    apply hx
    have he : s = 1 := orderOf_eq_one_iff.mp hh
    rw [he, Equiv.Perm.one_apply]
  obtain ⟨p,hprime,hd⟩ := Nat.exists_prime_and_dvd hn
  let t : Equiv.Perm V := s ^ (orderOf s / p)
  have ht : orderOf t = p := orderOf_pow_orderOf_div (by omega) hd
  have htw : Twisted A t := twisted_pow h _
  have hodd := asymmetric_twisted_order_odd ha htw
  rw [ht] at hodd
  refine ⟨p,t,hprime,hodd,ht,htw,?_⟩
  by_contra hnone
  push_neg at hnone
  have he : t = 1 := by
    apply Equiv.ext
    intro x
    exact hnone x
  rw [he, orderOf_one] at ht
  exact hprime.ne_one ht.symm

/-- Directly from an asymmetric unstable graph with connected cover,
extract an odd-prime inverse pair and its coloring obstruction. -/
theorem connected_cover_prime_obstruction [Finite V]
    (hs : Simple A) (hc : Connected (CDC A)) (hu : UnstableAsymmetric A) :
    ∃ (p : ℕ) (t : Equiv.Perm V), p.Prime ∧ p % 2 = 1 ∧
      orderOf t = p ∧ Twisted A t ∧ (∃ x, t x ≠ x) ∧
      ¬ ∃ c, OrbitColor A t c := by
  obtain ⟨s,h,hm,_⟩ := connected_cover_asymmetric_obstruction hs hc hu
  obtain ⟨p,t,hp,ho,ht,hT,hM⟩ := asymmetric_twisted_prime hu.1 h hm
  exact ⟨p,t,hp,ho,ht,hT,hM,asymmetric_forbids_orbit_color hu.1 hT hM⟩

/-- Moving equal powers on both endpoints removes a square from a column shift. -/
theorem column_remove_square {s r t : Equiv.Perm V}
    (hs : Twisted A s) (hr : Twisted A r)
    (hB : ∀ x y, B x y ↔ A x (s y))
    (he : s = r ^ 2 * t) (hcomm : Commute r t) (x y : V) :
    B (r.symm x) (r.symm y) ↔ A x (t y) := by
  have hr' := twisted_shift hr (r.symm x) (t y)
  rw [r.apply_symm_apply] at hr'
  have hmul : r * t = t * r := hcomm.eq
  have hst : s = r * t * r := calc
    s = r * r * t := by rw [he, pow_two]
    _ = r * (r * t) := mul_assoc _ _ _
    _ = r * (t * r) := congrArg (fun a => r * a) hmul
    _ = r * t * r := (mul_assoc _ _ _).symm
  calc
    B (r.symm x) (r.symm y) ↔ A (r.symm x) (s (r.symm y)) := hB _ _
    _ ↔ A (r.symm x) (r (t y)) := by
      rw [hst, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, r.apply_symm_apply]
    _ ↔ A x (t y) := hr'.symm

/-- Odd order permits every power to be written as an even power; moving half
of that power across an edge would create a loop. -/
theorem odd_order_orbit_independent {s : Equiv.Perm V} {p : ℕ}
    (h : Twisted A s) (hloop : ∀ x, ¬ A x x)
    (hp : s ^ p = 1) (ho : Odd p) (x : V) (n : ℕ) :
    ¬ A x ((s ^ n) x) := by
  obtain ⟨m,hm⟩ := exists_pow_eq_pow_two_mul hp ho n
  rw [hm, mul_comm 2 m, pow_mul, pow_two, Equiv.Perm.mul_apply]
  intro he
  apply hloop ((s ^ m) x)
  exact (twisted_shift (twisted_pow h m) x ((s ^ m) x)).mpr he

end PermutationReduction

section OddWalkReduction
variable {Q : Type*} {C : Q → Q → Prop}

/-- Closed walks in the same elementary representation as Connected and Cycle. -/
def OddClosed (C : Q → Q → Prop) (n : ℕ) : Prop :=
  n % 2 = 1 ∧ ∃ f : ℕ → Q, f n = f 0 ∧ ∀ i, i < n → C (f i) (f (i+1))

/-- A shortest odd closed walk has no repetition before its terminal vertex.
Splitting at repeated vertices yields two shorter closed walks of opposite parity. -/
theorem odd_closed_has_cycle (hloop : ∀ x, ¬ C x x)
    (h : ∃ n, OddClosed C n) : ∃ n, n % 2 = 1 ∧ Nonempty (Cycle C n) := by
  classical
  let n := Nat.find h
  have hw : OddClosed C n := Nat.find_spec h
  obtain ⟨hn,f,hend,hstep⟩ := hw
  have hmin : ∀ m, OddClosed C m → n ≤ m := fun m hm => Nat.find_min' h hm
  have hge : 3 ≤ n := by
    by_contra hh
    have h1 : n = 1 := by omega
    have he := hstep 0 (by omega)
    change C (f 0) (f 1) at he
    rw [← h1, hend] at he
    exact hloop _ he
  have hdistinct : ∀ i j, i < n → j < n → f i = f j → i = j := by
    have aux : ∀ i j, i < j → j < n → f i = f j → False := by
      intro i j hij hj heq
      let d := j-i
      have hd : 0 < d ∧ d < n := by dsimp [d]; omega
      by_cases hdo : d % 2 = 1
      · have hw : OddClosed C d := by
          refine ⟨hdo,fun t => f (i+t),?_,?_⟩
          · change f (i+d) = f (i+0)
            rw [show i+d=j by dsimp [d]; omega, Nat.add_zero]
            exact heq.symm
          · intro t ht
            change C (f (i+t)) (f (i+(t+1)))
            rw [← Nat.add_assoc]
            exact hstep (i+t) (by dsimp [d] at ht; omega)
        have hh := hmin d hw
        omega
      · let g : ℕ → Q := fun t => if t < i then f t else f (t+d)
        have hg0 : g 0 = f 0 := by
          change (if 0 < i then f 0 else f (0+d)) = f 0
          by_cases hi : 0 < i
          · rw [if_pos hi]
          · have hi0 : i = 0 := by omega
            have hdj : 0+d = j := by dsimp [d]; omega
            rw [if_neg hi, hdj, ← heq, hi0]
        have hgn : g (n-d) = f n := by
          change (if n-d < i then f (n-d) else f (n-d+d)) = f n
          rw [if_neg (show ¬ n-d < i by dsimp [d]; omega), show n-d+d=n by omega]
        have hw : OddClosed C (n-d) := by
          refine ⟨by omega,g,hgn.trans (hend.trans hg0.symm),?_⟩
          intro t ht
          change C (if t < i then f t else f (t+d))
            (if t + 1 < i then f (t+1) else f (t+1+d))
          by_cases hti : t < i
          · rw [if_pos hti]
            by_cases hti' : t + 1 < i
            · rw [if_pos hti']
              exact hstep t (by omega)
            · rw [if_neg hti', show t+1+d=j by dsimp [d]; omega, ← heq,
                show i=t+1 by omega]
              exact hstep t (by omega)
          · rw [if_neg hti, if_neg (show ¬ t + 1 < i by omega),
              show t+1+d=t+d+1 by omega]
            exact hstep (t+d) (by omega)
        have hh := hmin (n-d) hw
        omega
    intro i j hi hj heq
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact False.elim (aux i j hlt hj heq)
    · exact he
    · exact False.elim (aux j i hgt hi heq.symm)
  refine ⟨n, hn, ⟨⟨f, hge, hdistinct, ?_, ?_⟩⟩⟩
  · intro i hi
    exact hstep i (by omega)
  · have hh := hstep (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega, hend] at hh
    exact hh


/-- Mathlib supplies the even-closed-walk characterization of bipartite
simple graphs. The preceding lemma upgrades the odd walk to our simple cycle. -/
theorem nonbipartite_has_odd_cycle (G : SimpleGraph Q) (h : ¬ G.IsBipartite) :
    ∃ k, k % 2 = 1 ∧ Nonempty (Cycle G.Adj k) := by
  classical
  have hn : ¬ ∀ (u : Q) (w : G.Walk u u), Even w.length :=
    fun hh => h (SimpleGraph.isBipartite_iff_forall_walk_even_length.mpr hh)
  push_neg at hn
  obtain ⟨u,w,hw⟩ := hn
  have ho : w.length % 2 = 1 := by
    obtain ⟨a, ha⟩ := hw
    omega
  apply odd_closed_has_cycle (C := G.Adj) (fun _ => G.irrefl)
  exact ⟨w.length,ho,w.getVert,w.getVert_length.trans w.getVert_zero.symm,
    fun i hi => w.adj_getVert_succ hi⟩

/-- A projected graph with all moved-vertex edges represented cannot be
bipartite if the original permutation admits no orbit coloring. -/
theorem quotient_projection_odd_cycle {V : Type*} {A : V → V → Prop}
    (s : V ≃ V) (q : V → Q) (G : SimpleGraph Q)
    (hq : ∀ x, q (s x) = q x)
    (he : ∀ x y, A x y → s x ≠ x → s y ≠ y → G.Adj (q x) (q y))
    (hn : ¬ ∃ c, OrbitColor A s c) :
    ∃ k, k % 2 = 1 ∧ Nonempty (Cycle G.Adj k) := by
  classical
  apply nonbipartite_has_odd_cycle G
  intro hb
  obtain ⟨S,T,hST⟩ := hb.exists_isBipartiteWith
  let c : V → Bool := fun x => decide (q x ∈ S)
  apply hn
  refine ⟨c,?_,?_⟩
  · intro x
    change decide (q (s x) ∈ S) = decide (q x ∈ S)
    rw [hq x]
  · intro x y hxy hx hy
    have hadj := he x y hxy hx hy
    rcases hST.mem_of_adj hadj with h | h
    · have hyS : q y ∉ S := fun hh => (Set.disjoint_left.mp hST.disjoint) hh h.2
      change decide (q x ∈ S) ≠ decide (q y ∈ S)
      simp [h.1,hyS]
    · have hxS : q x ∉ S := fun hh => (Set.disjoint_left.mp hST.disjoint) hh h.1
      change decide (q x ∈ S) ≠ decide (q y ∈ S)
      simp [hxS,h.2]

end OddWalkReduction

#print axioms twisted_pow
#print axioms asymmetric_twisted_order_odd
#print axioms asymmetric_twisted_prime
#print axioms connected_cover_prime_obstruction
#print axioms column_remove_square
#print axioms odd_order_orbit_independent
#print axioms odd_closed_has_cycle
#print axioms nonbipartite_has_odd_cycle
#print axioms quotient_projection_odd_cycle

end MizziCore


namespace MizziCore

section ActualOrbitQuotient
variable {V : Type*} {A : V → V → Prop}

/-- The actual vertex orbit, represented by its set of vertices. -/
def orbitClass (s : Equiv.Perm V) (x : V) : Set V :=
  {y | s.SameCycle x y}

theorem orbitClass_eq_iff (s : Equiv.Perm V) (x y : V) :
    orbitClass s x = orbitClass s y ↔ s.SameCycle x y := by
  constructor
  · intro h
    have hy : y ∈ orbitClass s y := Equiv.Perm.SameCycle.refl s y
    rw [← h] at hy
    exact hy
  · intro h
    apply Set.ext
    intro z
    change s.SameCycle x z ↔ s.SameCycle y z
    exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

theorem orbitClass_shift (s : Equiv.Perm V) (x : V) :
    orbitClass s (s x) = orbitClass s x := by
  apply Set.ext
  intro z
  exact Equiv.Perm.sameCycle_apply_left

theorem orbitClass_pow (s : Equiv.Perm V) (x : V) (i : ℕ) :
    orbitClass s ((s ^ i) x) = orbitClass s x := by
  apply Set.ext
  intro z
  exact Equiv.Perm.sameCycle_pow_left

/-- All actual orbit classes are independent for an odd-order inverse pair. -/
theorem odd_orbitClass_independent [Finite V] {s : Equiv.Perm V} {p : ℕ}
    (ht : Twisted A s) (hl : ∀ x, ¬ A x x) (hp : s ^ p = 1) (ho : Odd p)
    {x y : V} (he : orbitClass s x = orbitClass s y) : ¬ A x y := by
  have h := (orbitClass_eq_iff s x y).mp he
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  rw [← hi]
  exact odd_order_orbit_independent ht hl hp ho x i

/-- An edge between two actual moved orbits. The ambient set type has
extra isolated vertices, which cannot belong to a cycle. -/
def orbitEdge (A : V → V → Prop) (s : Equiv.Perm V) (U W : Set V) : Prop :=
  ∃ x y, orbitClass s x = U ∧ orbitClass s y = W ∧
    s x ≠ x ∧ s y ≠ y ∧ A x y

def movedOrbitGraph (A : V → V → Prop) (s : Equiv.Perm V) : SimpleGraph (Set V) :=
  SimpleGraph.fromRel (orbitEdge A s)

theorem movedOrbitGraph_witness (hs : ∀ x y, A x y ↔ A y x)
    {s : Equiv.Perm V} {U W : Set V} (h : (movedOrbitGraph A s).Adj U W) :
    orbitEdge A s U W := by
  change (SimpleGraph.fromRel (orbitEdge A s)).Adj U W at h
  obtain ⟨_, he | he⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
  · exact he
  · obtain ⟨x, y, hx, hy, hmx, hmy, ha⟩ := he
    exact ⟨y, x, hy, hx, hmy, hmx, (hs x y).mp ha⟩

/-- The previous abstract projection lemma now applies to an actual graph
constructed from the input permutation, with no assumed projection. -/
theorem actual_odd_orbit_cycle [Finite V] {s : Equiv.Perm V} {p : ℕ}
    (ht : Twisted A s) (hl : ∀ x, ¬ A x x) (hp : s ^ p = 1) (ho : Odd p)
    (hn : ¬ ∃ c, OrbitColor A s c) :
    ∃ k, k % 2 = 1 ∧ Nonempty (Cycle (movedOrbitGraph A s).Adj k) := by
  apply quotient_projection_odd_cycle s (orbitClass s) (movedOrbitGraph A s)
    (orbitClass_shift s) _ hn
  intro x y hxy hx hy
  change (SimpleGraph.fromRel (orbitEdge A s)).Adj (orbitClass s x) (orbitClass s y)
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨?_, Or.inl ⟨x, y, rfl, rfl, hx, hy, hxy⟩⟩
  intro he
  exact odd_orbitClass_independent ht hl hp ho he hxy

/-- Actual odd orbit cycle from an asymmetric unstable graph whose CDC is connected. -/
theorem connected_cover_actual_prime_cycle [Finite V]
    (hs : Simple A) (hc : Connected (CDC A)) (hu : UnstableAsymmetric A) :
    ∃ (p : ℕ) (s : Equiv.Perm V), p.Prime ∧ p % 2 = 1 ∧
      orderOf s = p ∧ Twisted A s ∧
      ∃ k, k % 2 = 1 ∧ Nonempty (Cycle (movedOrbitGraph A s).Adj k) := by
  obtain ⟨p, s, hp, ho, hord, ht, _, hn⟩ := connected_cover_prime_obstruction hs hc hu
  have hpow : s ^ p = 1 := (orderOf_dvd_iff_pow_eq_one).mp (by simp [hord])
  have hodd : Odd p := ⟨p / 2, by omega⟩
  exact ⟨p, s, hp, ho, hord, ht, actual_odd_orbit_cycle ht hs.1 hpow hodd hn⟩

/-- A moved vertex of a prime-order permutation has p different labels.
Mathlib's cycleOf is the permutation restricted to that actual orbit. -/
theorem prime_orbit_label_injective [Fintype V] {s : Equiv.Perm V} {p : ℕ}
    (hp : p.Prime) (hord : orderOf s = p) {x : V} (hx : s x ≠ x) :
    Function.Injective (fun i : Fin p => (s ^ i.val) x) := by
  classical
  have hd : orderOf (s.cycleOf x) ∣ p := by
    rw [← hord]
    exact Equiv.Perm.orderOf_cycleOf_dvd_orderOf s x
  have hmove : (s.cycleOf x) x ≠ x := by
    rw [Equiv.Perm.cycleOf_apply_self]
    exact hx
  have hc : orderOf (s.cycleOf x) = p := by
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · have he := orderOf_eq_one_iff.mp h
      exact False.elim (hmove (by rw [he, Equiv.Perm.one_apply]))
    · exact h
  intro i j hij
  have he : ((s.cycleOf x) ^ i.val) x = ((s.cycleOf x) ^ j.val) x := by
    simpa only [Equiv.Perm.cycleOf_pow_apply_self] using hij
  have hpow : (s.cycleOf x) ^ i.val = (s.cycleOf x) ^ j.val :=
    (Equiv.Perm.IsCycle.pow_eq_pow_iff (s.isCycle_cycleOf hx)).mpr ⟨x, hmove, he⟩
  have hm := (isOfFinOrder_of_finite (s.cycleOf x)).pow_eq_pow_iff_modEq.mp hpow
  change i.val % orderOf (s.cycleOf x) = j.val % orderOf (s.cycleOf x) at hm
  rw [hc, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hm
  exact Fin.ext hm

/-- The same labels exhaust the actual orbit. -/
theorem prime_orbit_label_surjective [Finite V] {s : Equiv.Perm V} {p : ℕ}
    (hord : orderOf s = p) {x y : V} (h : orbitClass s x = orbitClass s y) :
    ∃ i : Fin p, (s ^ i.val) x = y := by
  obtain ⟨i, hi, he⟩ := ((orbitClass_eq_iff s x y).mp h).exists_pow_eq'
  rw [hord] at hi
  exact ⟨⟨i, hi⟩, he⟩

end ActualOrbitQuotient

#print axioms orbitClass_eq_iff
#print axioms orbitClass_shift
#print axioms orbitClass_pow
#print axioms odd_orbitClass_independent
#print axioms movedOrbitGraph_witness
#print axioms actual_odd_orbit_cycle
#print axioms connected_cover_actual_prime_cycle
#print axioms prime_orbit_label_injective
#print axioms prime_orbit_label_surjective

end MizziCore
