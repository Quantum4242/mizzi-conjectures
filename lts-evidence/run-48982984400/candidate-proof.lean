import OMAStatements.S_arxiv_2603_27559
import Mathlib

/- Source module: MizziPrimeQuotient -/
namespace OMA.S_arxiv_2603_27559

variable {V X : Type*}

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

-- No assumptions of Original1/Original2/Strengthened2 are added as axioms.

end OMA.S_arxiv_2603_27559

namespace OMA.S_arxiv_2603_27559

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


end OMA.S_arxiv_2603_27559

namespace OMA.S_arxiv_2603_27559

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


end OMA.S_arxiv_2603_27559

namespace OMA.S_arxiv_2603_27559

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


end OMA.S_arxiv_2603_27559

namespace OMA.S_arxiv_2603_27559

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
    fun hh => h (SimpleGraph.two_colorable_iff_forall_loop_even.mpr hh)
  push_neg at hn
  obtain ⟨u,w,hw⟩ := hn
  have ho : w.length % 2 = 1 := by
    obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hw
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


end OMA.S_arxiv_2603_27559


namespace OMA.S_arxiv_2603_27559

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


end OMA.S_arxiv_2603_27559

/- Source module: MizziPrimeLift -/
namespace OMA.S_arxiv_2603_27559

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


end OMA.S_arxiv_2603_27559

/- Source module: MizziFinal2Fixed -/
namespace OMA.S_arxiv_2603_27559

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


end OMA.S_arxiv_2603_27559

/- Source module: MizziFirstReduction -/
namespace OMA.S_arxiv_2603_27559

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


end OMA.S_arxiv_2603_27559

/- Source module: MizziFirstTwoPower -/
namespace OMA.S_arxiv_2603_27559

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


end OMA.S_arxiv_2603_27559

/- Source module: MizziFirstFinal -/
/-! Candidate end-to-end formalization of the first conjecture.
    The preceding five modules were checked by the user in Lean 4.36.0.
    This new module has not yet been compiled. -/

namespace OMA.S_arxiv_2603_27559

section Arithmetic

private theorem first_pow_dvd (a b : ℕ) (h : a ≤ b) : 2^a ∣ 2^b := by
  refine ⟨2^(b-a), ?_⟩
  rw [← pow_add, show a+(b-a)=b by omega]

private theorem first_two_pow_pos (b : ℕ) : 0 < (2:ℕ)^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ]; omega

private theorem first_two_pow_even (b : ℕ) (hb : 0 < b) :
    2 ≤ 2^b ∧ 2^b % 2 = 0 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b = d+1 := ⟨b-1, by omega⟩
  rw [hd, pow_succ]
  have hp : 0 < (2:ℕ)^d := first_two_pow_pos d
  omega

private def firstModFin {P L : ℕ} (hL : 0 < L) (x : Fin P) : Fin L :=
  ⟨x.val % L, Nat.mod_lt _ hL⟩

private theorem first_reflect_sum_mod {P L : ℕ} (hd : L ∣ P) (c x : Fin P) :
    Nat.ModEq L (x.val + (reflection c x).val) c.val := by
  have hc := c.isLt
  have hx := x.isLt
  have hsum : x.val + (reflection c x).val = c.val ∨
      x.val + (reflection c x).val = P + c.val := by
    change x.val + rv P c.val x.val = c.val ∨ x.val + rv P c.val x.val = P+c.val
    unfold rv
    split <;> omega
  rcases hsum with h | h
  · rw [h]
  · rw [h]
    change (P+c.val)%L = c.val%L
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]

/-- Reflection commutes with reducing coordinates to a common divisor. -/
theorem first_reflection_mod {P L : ℕ} (hL : 0 < L) (hd : L ∣ P) (c x : Fin P) :
    firstModFin hL (reflection c x) =
      reflection (firstModFin hL c) (firstModFin hL x) := by
  have h1 := first_reflect_sum_mod hd c x
  have h2 := first_reflect_sum_mod (dvd_refl L) (firstModFin hL c) (firstModFin hL x)
  have hc : Nat.ModEq L c.val (firstModFin hL c).val := by
    change c.val%L = (c.val%L)%L
    rw [Nat.mod_mod]
  have hx : Nat.ModEq L x.val (firstModFin hL x).val := by
    change x.val%L = (x.val%L)%L
    rw [Nat.mod_mod]
  have hh := Nat.ModEq.add_left_cancel hx ((h1.trans hc).trans h2.symm)
  change (reflection c x).val % L =
    (reflection (firstModFin hL c) (firstModFin hL x)).val % L at hh
  apply Fin.ext
  change (reflection c x).val % L = (reflection (firstModFin hL c) (firstModFin hL x)).val
  exact hh.trans (Nat.mod_eq_of_lt (reflection (firstModFin hL c) (firstModFin hL x)).isLt)

private theorem first_pow_reduce {V : Type*} {s : Equiv.Perm V} {P : ℕ}
    (hp : s^P = 1) (n : ℕ) : s^(n%P) = s^n := by
  calc
    s^(n%P) = s^(n%P) * s^(P*(n/P)) := by rw [pow_mul, hp, one_pow, mul_one]
    _ = s^(n%P + P*(n/P)) := (pow_add _ _ _).symm
    _ = s^n := congrArg (fun i : ℕ => s^i) (Nat.mod_add_div n P)

end Arithmetic

section Rotation
variable {V : Type*} {A : V → V → Prop} {s : Equiv.Perm V}

/-- Rotate the quotient cycle to start at a shortest nontrivial orbit. -/
theorem first_minimal_representatives [Fintype V] {a k : ℕ} (hp : s^(2^a) = 1)
    (hk : 3 ≤ k) (rep : ℕ → V) (c : ℕ → ℕ)
    (hm : ∀ i, i < k → s (rep i) ≠ rep i)
    (hd : ∀ i j, i < k → j < k → orbitClass s (rep i) = orbitClass s (rep j) → i = j)
    (he : ∀ i, i+1 < k → A (rep i) ((s^c i) (rep (i+1))))
    (hc : A (rep (k-1)) ((s^c (k-1)) (rep 0))) :
    ∃ (L : ℕ) (r : ℕ → V) (d : ℕ → ℕ),
      2 ≤ L ∧ L%2 = 0 ∧ L ∣ 2^a ∧ firstOrbitLength s (r 0) = L ∧
      (∀ i, i < k → L ∣ firstOrbitLength s (r i)) ∧
      (∀ i, i < k → s (r i) ≠ r i) ∧
      (∀ i j, i < k → j < k → orbitClass s (r i) = orbitClass s (r j) → i = j) ∧
      (∀ i, i+1 < k → A (r i) ((s^d i) (r (i+1)))) ∧
      A (r (k-1)) ((s^d (k-1)) (r 0)) := by
  classical
  let Q : ℕ → Prop := fun b => ∃ i, i < k ∧ 0 < b ∧ b ≤ a ∧ firstOrbitLength s (rep i) = 2^b
  have hQ : ∃ b, Q b := by
    obtain ⟨b,hb,hba,hl⟩ := first_orbitLength_two_power s hp (hm 0 (by omega))
    exact ⟨b,0,by omega,hb,hba,hl⟩
  let b := Nat.find hQ
  obtain ⟨m,hmk,hb,hba,hmL⟩ := Nat.find_spec hQ
  let L := 2^b
  have hLev := first_two_pow_even b hb
  let rot : ℕ → ℕ := fun i => if m+i < k then m+i else m+i-k
  have hrot0 : rot 0 = m := by simp [rot, hmk]
  have hrotk : rot k = rot 0 := by
    rw [hrot0]
    dsimp [rot]
    split <;> omega
  have hrlt (i : ℕ) (hi : i < k) : rot i < k := by
    dsimp [rot]
    split <;> omega
  have hrinj (i j : ℕ) (hi : i < k) (hj : j < k) (h : rot i = rot j) : i = j := by
    dsimp [rot] at h
    split_ifs at h <;> omega
  have hrsucc (i : ℕ) (hi : i < k) : rot (i+1) = if rot i + 1 < k then rot i + 1 else 0 := by
    dsimp [rot]
    split_ifs <;> omega
  have hedge (i : ℕ) (hi : i < k) : A (rep (rot i)) ((s^c (rot i)) (rep (rot (i+1)))) := by
    rw [hrsucc i hi]
    by_cases h : rot i+1 < k
    · rw [if_pos h]
      exact he _ h
    · rw [if_neg h]
      have hh : rot i = k-1 := by have := hrlt i hi; omega
      rw [hh]
      exact hc
  refine ⟨L, fun i => rep (rot i), fun i => c (rot i), hLev.1, hLev.2,
    first_pow_dvd b a hba, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change firstOrbitLength s (rep (rot 0)) = L
    rw [hrot0]
    exact hmL
  · intro i hi
    obtain ⟨j,hj,hja,hjL⟩ := first_orbitLength_two_power s hp (hm (rot i) (hrlt i hi))
    have hbmin : b ≤ j := Nat.find_min' hQ (show Q j from ⟨rot i,hrlt i hi,hj,hja,hjL⟩)
    change L ∣ firstOrbitLength s (rep (rot i))
    rw [hjL]
    exact first_pow_dvd b j hbmin
  · intro i hi
    exact hm (rot i) (hrlt i hi)
  · intro i j hi hj h
    exact hrinj i j hi hj (hd (rot i) (rot j) (hrlt i hi) (hrlt j hj) h)
  · intro i hi
    exact hedge i (by omega)
  · have h := hedge (k-1) (by omega)
    rw [show k-1+1=k by omega, hrotk] at h
    exact h

end Rotation

section ActualBlocks
variable {V : Type*} {A B : V → V → Prop} {s : Equiv.Perm V} {P L k : ℕ}

/-- Construct the audited abstract BlockData from genuine permutation orbits.
    P is a global period, and L is the shortest local period on the cycle. -/
noncomputable def first_actual_blocks [Fintype V] (hP : 0 < P) (hL : 0 < L)
    (hLP : L ∣ P) (hk : 3 ≤ k) (hp : s^P = 1) (ht : Twisted A s)
    (rep : ℕ → V) (c : ℕ → Fin P)
    (hperiod : firstOrbitLength s (rep 0) = L)
    (hdiv : ∀ i, i < k → L ∣ firstOrbitLength s (rep i))
    (hm : ∀ i, i < k → s (rep i) ≠ rep i)
    (hd : ∀ i j, i < k → j < k → orbitClass s (rep i) = orbitClass s (rep j) → i = j)
    (he : ∀ i, i+1 < k → A (rep i) ((s^(c i).val) (rep (i+1))))
    (hc : A (rep (k-1)) ((s^(c (k-1)).val) (rep 0))) :
    BlockData A k (fun i => firstModFin hL (c i)) := by
  classical
  let block : ℕ → V → Prop := fun i v => orbitClass s v = orbitClass s (rep i)
  let Q : V → Prop := fun v => ∃ z : Fin P, ∃ i : ℕ, i < k ∧ (s^z.val) (rep i) = v
  let label : V → Fin P := fun v => if h : Q v then Classical.choose h else ⟨0,hP⟩
  have hblockLabel (i : ℕ) (v : V) (hi : i < k) (hv : block i v) : Q v := by
    have hh : orbitClass s (rep i) = orbitClass s v := hv.symm
    obtain ⟨n,hn⟩ := ((orbitClass_eq_iff s _ _).mp hh).exists_nat_pow_eq
    refine ⟨⟨n%P,Nat.mod_lt _ hP⟩,i,hi,?_⟩
    change (s^(n%P)) (rep i) = v
    rw [first_pow_reduce hp]
    exact hn
  have hlabelAt (i : ℕ) (v : V) (hi : i < k) (hv : block i v) :
      (s^(label v).val) (rep i) = v := by
    have hq := hblockLabel i v hi hv
    obtain ⟨j,hj,hz⟩ := Classical.choose_spec hq
    have hlabel : label v = Classical.choose hq := by simp [label,hq]
    rw [← hlabel] at hz
    have hcl : orbitClass s (rep j) = orbitClass s (rep i) := by
      calc
        orbitClass s (rep j) = orbitClass s ((s^(label v).val) (rep j)) := (orbitClass_pow s _ _).symm
        _ = orbitClass s v := congrArg (orbitClass s) hz
        _ = orbitClass s (rep i) := hv
    have hji := hd j i hj hi hcl
    simpa only [hji] using hz
  let residue : V → Fin L := fun v => firstModFin hL (label v)
  have hres (i : ℕ) (hi : i < k) (z : Fin P) (v : V) (hz : (s^z.val) (rep i) = v) :
      residue v = firstModFin hL z := by
    have hv : block i v := by
      change orbitClass s v = orbitClass s (rep i)
      rw [← hz]
      exact orbitClass_pow s _ _
    apply Fin.ext
    change (label v).val % L = z.val % L
    exact first_label_common_mod s (hm i hi) (hdiv i hi) ((hlabelAt i v hi hv).trans hz.symm)
  have hle : L ≤ P := Nat.le_of_dvd hP hLP
  let start : Fin L → V := fun x => (s^x.val) (rep 0)
  let next : ℕ → V → V := fun i v => (s^(reflection (c i) (label v)).val) (rep (i+1))
  refine ⟨block, residue, start, ?_, ?_, ?_, next, ?_, ?_, ?_, ?_⟩


  · intro x
    exact orbitClass_pow s _ _
  · intro x
    let z : Fin P := ⟨x.val, lt_of_lt_of_le x.isLt hle⟩
    have hh := hres 0 (by omega) z (start x) rfl
    apply Fin.ext
    exact (congrArg Fin.val hh).trans (Nat.mod_eq_of_lt x.isLt)
  · intro i j v hi hj hv hw
    exact hd i j hi hj (hv.symm.trans hw)
  · intro i v hi hv
    exact orbitClass_pow s _ _
  · intro i v hi hv
    have hh := prime_reflection_edge ht hp (c i) (label v) (he i hi)
    rw [hlabelAt i v (by omega) hv] at hh
    exact hh
  · intro i v hi hv
    change residue (next i v) = reflection (firstModFin hL (c i)) (firstModFin hL (label v))
    rw [hres (i+1) hi (reflection (c i) (label v)) (next i v) rfl]
    exact first_reflection_mod hL hLP _ _
  · intro v hv
    have hh := prime_reflection_edge ht hp (c (k-1)) (label v) hc
    rw [hlabelAt (k-1) v (by omega) hv] at hh
    have hred := first_label_mod_apply s (rep 0) (reflection (c (k-1)) (label v)).val
    rw [hperiod] at hred
    have hr := congrArg Fin.val (first_reflection_mod hL hLP (c (k-1)) (label v))
    change (reflection (c (k-1)) (label v)).val % L =
      (reflection (firstModFin hL (c (k-1))) (firstModFin hL (label v))).val at hr
    rw [hr] at hred
    change A v ((s^(reflection (firstModFin hL (c (k-1))) (firstModFin hL (label v))).val) (rep 0))
    rw [hred]
    exact hh

private theorem first_column_twisted (ht : Twisted A s)
    (hcol : ∀ x y, B x y ↔ A x (s y)) : Twisted B s := by
  intro x y
  calc
    B (s x) (s.symm y) ↔ A (s x) (s (s.symm y)) := hcol _ _
    _ ↔ A (s x) y := by rw [s.apply_symm_apply]
    _ ↔ A x (s y) := twisted_shift ht _ _
    _ ↔ B x y := (hcol _ _).symm

private theorem first_column_edge (hp : s^P = 1) (one : Fin P) (hone : one.val = 1)
    (hcol : ∀ x y, B x y ↔ A x (s y)) (x y : V) (c : Fin P)
    (he : A x ((s^c.val) y)) : B x ((s^(reflection c one).val) y) := by
  apply (hcol _ _).mpr
  have hsum : 1 + (reflection c one).val = c.val ∨
      1 + (reflection c one).val = P+c.val := by
    have h1 := one.isLt
    have h2 := c.isLt
    change 1 + rv P c.val one.val = c.val ∨ 1 + rv P c.val one.val = P+c.val
    rw [hone]
    unfold rv
    split <;> omega
  have hpow : s * s^(reflection c one).val = s^(1+(reflection c one).val) := by rw [pow_add, pow_one]
  rw [← Equiv.Perm.mul_apply, hpow]
  rcases hsum with h | h
  · rw [h]; exact he
  · rw [h,pow_add,hp,one_mul]; exact he

/-- A column shift changes every reduced reflection constant by one modulo L. -/
theorem first_column_parity (hL : 2 ≤ L) (hLe : L%2 = 0) (hLP : L ∣ P)
    (one : Fin P) (hone : one.val = 1) (c : Fin P) :
    ((firstModFin (by omega : 0 < L) c).val +
      (firstModFin (by omega : 0 < L) (reflection c one)).val)%2 = 1 := by
  have hpos : 0 < L := by omega
  rw [first_reflection_mod hpos hLP]
  have h1 : (firstModFin hpos one).val = 1 := by
    change one.val%L = 1
    rw [hone, Nat.mod_eq_of_lt (by omega : 1 < L)]
  have h2 := (firstModFin hpos c).isLt
  change ((firstModFin hpos c).val + rv L (firstModFin hpos c).val (firstModFin hpos one).val)%2 = 1
  rw [h1]
  unfold rv
  split <;> omega

/-- Obtain the two different cycle types in the two column-related graphs. -/
theorem first_even_actual_pair [Fintype V] {a : ℕ} (hp : s^(2^a) = 1)
    (ht : Twisted A s) (hcol : ∀ x y, B x y ↔ A x (s y))
    (hs : ∀ x y, A x y ↔ A y x) (ho : k%2 = 1)
    (C : Cycle (movedOrbitGraph A s).Adj k) :
    (HasTwo A k ∧ Nonempty (Cycle B (2*k))) ∨
    (HasTwo B k ∧ Nonempty (Cycle A (2*k))) := by
  obtain ⟨r,d,hm,hd,he,hc⟩ := first_cycle_representatives hs C
  obtain ⟨L,rep,c,hL,hLe,hLP,hperiod,hdiv,hm',hd',he',hc'⟩ :=
    first_minimal_representatives hp C.length_ge r d hm hd he hc
  let P := 2^a
  have hP : 0 < P := first_two_pow_pos a
  have hL' : 0 < L := by omega
  have hle : L ≤ P := Nat.le_of_dvd hP hLP
  let one : Fin P := ⟨1,by omega⟩
  let ca : ℕ → Fin P := fun i => ⟨c i%P,Nat.mod_lt _ hP⟩
  let cb : ℕ → Fin P := fun i => reflection (ca i) one
  have ha (i : ℕ) (hi : i+1 < k) : A (rep i) ((s^(ca i).val) (rep (i+1))) := by
    change A (rep i) ((s^(c i%P)) (rep (i+1)))
    rw [first_pow_reduce hp]
    exact he' i hi
  have hac : A (rep (k-1)) ((s^(ca (k-1)).val) (rep 0)) := by
    change A (rep (k-1)) ((s^(c (k-1)%P)) (rep 0))
    rw [first_pow_reduce hp]
    exact hc'
  have hb (i : ℕ) (hi : i+1 < k) : B (rep i) ((s^(cb i).val) (rep (i+1))) :=
    first_column_edge hp one rfl hcol _ _ (ca i) (ha i hi)
  have hbc : B (rep (k-1)) ((s^(cb (k-1)).val) (rep 0)) :=
    first_column_edge hp one rfl hcol _ _ (ca (k-1)) hac
  let D := first_actual_blocks hP hL' hLP C.length_ge hp ht rep ca hperiod hdiv hm' hd' ha hac
  let E := first_actual_blocks hP hL' hLP C.length_ge hp (first_column_twisted ht hcol)
    rep cb hperiod hdiv hm' hd' hb hbc
  exact even_pair_from_blocks D E C.length_ge ho hL hLe (fun i => first_column_parity hL hLe hLP one rfl (ca i))

end ActualBlocks

section Finish
variable {V W : Type*} {A : V → V → Prop} {B : W → W → Prop}

private def firstMapCycle (e : V ≃ W) (he : ∀ x y, A x y ↔ B (e x) (e y))
    {k : ℕ} (C : Cycle A k) : Cycle B k where
  vertex i := e (C.vertex i)
  length_ge := C.length_ge
  distinct i j hi hj h := C.distinct i j hi hj (e.injective h)
  step i hi := (he _ _).mp (C.step i hi)
  close := (he _ _).mp C.close

private theorem first_map_nonempty {k : ℕ} (h : Iso A B) (hc : Nonempty (Cycle A k)) :
    Nonempty (Cycle B k) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨C⟩ := hc
  exact ⟨firstMapCycle e he C⟩

private theorem first_map_two {k : ℕ} (h : Iso A B) (hc : HasTwo A k) : HasTwo B k := by
  obtain ⟨e,he⟩ := h
  obtain ⟨C,D,hs⟩ := hc
  refine ⟨firstMapCycle e he C, firstMapCycle e he D, ?_⟩
  intro i j hi hj hh
  exact hs i j hi hj (e.injective hh)

/-- Final statement: no extra layout, orbit or coloring assumptions. -/
theorem original1_final : Original1 := by
  intro n A B hsA hsB hcA hcB hn hi
  obtain ⟨D,s,hsD,hDB,hnD,ht,hcol,_⟩ := first_column_reduction hsA hsB hcA hcB hn hi
  obtain ⟨E,t,a,hsE,hED,_,ht',hp,hcol',hcolor⟩ := first_two_power_reduction hsA hsD ht hcol hnD
  obtain ⟨k,ho,⟨C⟩⟩ := first_actual_odd_cycle hsA hsE ht' hcol' hcolor
  have hEB := first_iso_trans hED hDB
  refine ⟨k,C.length_ge,ho,?_⟩
  rcases first_even_actual_pair hp ht' hcol' hsA.2 ho C with h | h
  · exact Or.inl ⟨h.1,first_map_nonempty hEB h.2⟩
  · exact Or.inr ⟨first_map_two hEB h.1,h.2⟩

end Finish


end OMA.S_arxiv_2603_27559

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_27559.main :=
  ⟨OMA.S_arxiv_2603_27559.original1_final, OMA.S_arxiv_2603_27559.original2_final⟩
