import ParityScalarTriangle
/-!
# Partition of the Gaussian contraction sum

A label on each of XY, HX, HY specifies one weight. Assume a response
written in terms of covariances summed over prefixes of the integration
history. The theorem identifies exactly which labels it counts, with
multiplicity, including ties and the terminal label.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace YMCS.CloverTail.Wick

abbrev Array3 := ℕ → ℕ → ℕ → ℝ

def top (a c e : ℕ) := max a (max c e)
def mid (a c e : ℕ) := max (min c e) (min a (max c e))
def low (a c e : ℕ) := min a (min c e)

def mark (P : Prop) (x : ℝ) := if P then x else 0

lemma merge {P Q : Prop} (x : ℝ) (d : P → Q → False) :
    mark P x + mark Q x = mark (P ∨ Q) x := by
  by_cases h : P
  · simp [mark,h,show ¬ Q from d h]
  · simp [mark,h]

lemma pick (P Q : Prop) (x : ℝ) (h : P ↔ Q) : mark P x = mark Q x := by rw [h]

variable (w b n r m j i a c e : ℕ)

def old (n j a c e : ℕ) (x : ℝ) :=
  mark (a = j ∧ c < j-n ∧ e < j-n) x +
  mark (a < j-n ∧ c = j ∧ e < j-n) x +
  mark (a < j-n ∧ c < j-n ∧ e = j) x +
  mark (a = j ∧ c < j-n ∧ e = j) x +
  mark (a = j ∧ c = j ∧ e < j-n) x

def correction (r j i a c e : ℕ) (x : ℝ) :=
  mark (a = j ∧ c < i-r ∧ e = i) x +
  mark (a = i ∧ c < i-r ∧ e = j) x +
  mark (a = j ∧ c = i ∧ e < i-r) x +
  mark (a = i ∧ c = j ∧ e < i-r) x

lemma old_eq (x : ℝ) :
    old n j a c e x =
      mark (top a c e = j ∧ (mid a c e < j-n ∨
        (mid a c e = j ∧ low a c e < j-n ∧ a ≠ low a c e))) x := by
  unfold old
  rw [merge _ (by omega),merge _ (by omega),merge _ (by omega),merge _ (by omega)]
  apply pick
  unfold low mid top
  omega

lemma correction_eq (h : i < j) (x : ℝ) :
    correction r j i a c e x =
      mark (mid a c e = i ∧ top a c e = j ∧ low a c e < i-r ∧ a ≠ low a c e) x := by
  unfold correction
  rw [merge _ (by omega),merge _ (by omega),merge _ (by omega)]
  apply pick
  unfold low mid top
  omega

def row (w b n r j a c e : ℕ) (x : ℝ) :=
  if j < w-b ∨ w+b ≤ j then
    mark (a < j+1 ∧ c < j+1 ∧ e < j+1) x - mark (a < j ∧ c < j ∧ e < j) x
  else old n j a c e x + ∑ i ∈ Ico (j-n) j, correction r j i a c e x

lemma unique (S : Finset ℕ) (k : ℕ) (P : ℕ → Prop) (x : ℝ) :
    (∑ i ∈ S, mark (k = i ∧ P i) x) = mark (k ∈ S ∧ P k) x := by
  by_cases h : k ∈ S
  · rw [sum_eq_single_of_mem k h]
    · simp [mark,h]
    · intro i _ hi
      simp [mark,Ne.symm hi]
  · rw [sum_eq_zero]
    · simp [mark,h]
    · intro i hi
      simp [mark,show k ≠ i from fun d => h (d.symm ▸ hi)]

lemma span (x : ℝ) :
    (∑ i ∈ Ico (j-n) j, correction r j i a c e x) =
      mark (top a c e = j ∧ j-n ≤ mid a c e ∧ mid a c e < j ∧
        low a c e < mid a c e-r ∧ a ≠ low a c e) x := by
  rw [sum_congr (rfl : Ico (j-n) j = _) (fun i hi =>
    correction_eq r j i a c e (mem_Ico.mp hi).2 x)]
  rw [unique,mem_Ico]
  apply pick
  omega

lemma row_eq (x : ℝ) :
    row w b n r j a c e x = mark (top a c e = j ∧ omitted w b n r a c e) x := by
  unfold row
  split
  · rename_i out
    have t : top a c e = j → omitted w b n r a c e := by
      intro d
      exact Or.inl (show top a c e < w-b ∨ w+b ≤ top a c e by rw [d]; exact out)
    rw [and_iff_left_of_imp t]
    unfold mark top
    split_ifs <;> first | ring1 | omega
  · rename_i ins
    rw [old_eq,span,merge _ (by omega)]
    apply pick
    change _ ↔ top a c e = j ∧ ((top a c e < w-b ∨ w+b ≤ top a c e) ∨
      mid a c e < top a c e-n ∨
      (mid a c e = top a c e ∧ low a c e < top a c e-n ∧ a ≠ low a c e) ∨
      (top a c e-n ≤ mid a c e ∧ mid a c e < top a c e ∧
        low a c e < mid a c e-r ∧ a ≠ low a c e))
    omega

#print axioms row_eq

def all (m : ℕ) (W : Array3) :=
  ∑ a ∈ range (m+1), ∑ c ∈ range (m+1), ∑ e ∈ range (m+1), W a c e

lemma exchange (S : Finset ℕ) (f : ℕ → Array3) :
    (∑ j ∈ S, all m (f j)) = all m fun a c e => ∑ j ∈ S, f j a c e := by
  unfold all
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_comm

def masked (W : Array3) (a c e : ℕ) := mark (omitted w b n r a c e) (W a c e)

theorem labels (W : Array3) :
    (∑ j ∈ range (m+1), all m (fun a c e => row w b n r j a c e (W a c e))) =
      all m (masked w b n r W) := by
  rw [exchange m _ (fun j a c e => row w b n r j a c e (W a c e))]
  unfold all
  refine sum_congr rfl fun a ha => sum_congr rfl fun c hc => sum_congr rfl fun e he => ?_
  simp only [row_eq]
  rw [unique]
  have h : top a c e ∈ range (m+1) := by
    simp only [mem_range] at ha hc he ⊢
    unfold top
    omega
  simp [masked,h]

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (C : ℕ → E)

def weight (a c e : ℕ) := T (C a) (C c) (C e)
def prior (j : ℕ) := ∑ a ∈ range j, C a
def total (m : ℕ) (P : ℕ → Prop) := ∑ a ∈ range (m+1) with P a, C a

omit [Module ℝ E] in
lemma earlier (h : j ≤ m+1) :
    total C m (fun a => a < j) = prior C j := by
  unfold total prior
  refine sum_congr ?_ (fun _ _ => rfl)
  ext
  simp only [mem_filter,mem_range]
  omega

omit [Module ℝ E] in
lemma one (h : j ≤ m) : total C m (fun a => a = j) = C j := by
  unfold total
  refine Eq.trans ?_ (sum_singleton C j)
  refine sum_congr ?_ (fun _ _ => rfl)
  ext
  simp only [mem_filter,mem_range,mem_singleton]
  omega

lemma block (m : ℕ) (P Q R : ℕ → Prop) :
    T (total C m P) (total C m Q) (total C m R) =
      all m fun a c e => mark (P a ∧ Q c ∧ R e) (weight T C a c e) := by
  unfold total all
  rw [map_sum T,LinearMap.sum_apply,LinearMap.sum_apply,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases p : P a
  · rw [if_pos p,map_sum (T (C a)),LinearMap.sum_apply,sum_filter]
    refine sum_congr rfl fun c _ => ?_
    by_cases q : Q c
    · rw [if_pos q,map_sum,sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases y : R e <;> simp [mark,p,q,y,weight]
    · simp [q,mark]
  · simp [p,mark]

#print axioms labels
#print axioms block

def finished (j : ℕ) := T (prior C j) (prior C j) (prior C j)

def inherited (n j : ℕ) :=
  let U := prior C (j-n)
  let A := C j
  T A U U + T U A U + T U U A + T A U A + T A A U

def transported (r j i : ℕ) :=
  let V := prior C (i-r)
  T (C j) V (C i) + T (C i) V (C j) + T (C j) (C i) V + T (C i) (C j) V

def atScale (w b n r j : ℕ) :=
  if j < w-b ∨ w+b ≤ j then finished T C (j+1) - finished T C j
  else inherited T C n j + ∑ i ∈ Ico (j-n) j, transported T C r j i

lemma all_add (m : ℕ) (f g : Array3) :
    all m (fun a c e => f a c e + g a c e) = all m f + all m g := by
  simp only [all,sum_add_distrib]

lemma all_sub (m : ℕ) (f g : Array3) :
    all m (fun a c e => f a c e - g a c e) = all m f - all m g := by
  simp only [all,sum_sub_distrib]

lemma inherited_eq (h : j ≤ m) :
    inherited T C n j = all m fun a c e => old n j a c e (weight T C a c e) := by
  have d : j-n ≤ m+1 := by omega
  simp only [inherited,old,all_add,← block,earlier m (j-n) C d,one m j C h]

lemma transported_eq (h : j ≤ m) (d : i < j) :
    transported T C r j i = all m fun a c e => correction r j i a c e (weight T C a c e) := by
  have s : i-r ≤ m+1 := by omega
  have t : i ≤ m := by omega
  simp only [transported,correction,all_add,← block,earlier m (i-r) C s,one m j C h,one m i C t]

lemma atScale_eq (h : j ≤ m) :
    atScale T C w b n r j = all m fun a c e => row w b n r j a c e (weight T C a c e) := by
  unfold atScale
  split
  · rename_i out
    have p : j+1 ≤ m+1 := by omega
    have q : j ≤ m+1 := by omega
    simp only [row,if_pos out,finished,all_sub,← block,earlier m (j+1) C p,earlier m j C q]
  · rename_i inside
    simp only [row,if_neg inside,all_add]
    rw [inherited_eq n m j T C h]
    congr 1
    rw [← exchange m (Ico (j-n) j)
      (fun i a c e => correction r j i a c e (weight T C a c e))]
    exact sum_congr rfl fun i hi => transported_eq r m j i T C h (mem_Ico.mp hi).2

theorem partition :
    (∑ j ∈ range (m+1), atScale T C w b n r j) =
      all m (masked w b n r (weight T C)) := by
  rw [← labels]
  exact sum_congr rfl fun j hj => atScale_eq w b n r m j T C (Nat.le_of_lt_succ (mem_range.mp hj))

#print axioms partition

open YMCS.Torus.ParityClover.Grid

/-- To use the library criterion it suffices to give the covariance formula at
each scale and estimates on the single unmasked trilinear form. -/
theorem to_triangles (u : ℕ) {q A B R : ℝ}
    (d : R = ∑ j ∈ range (w+u+1), atScale T C w b n r j)
    (high : ∀ a ∈ range (w+u+1), ∀ c ∈ range (w+u+1), ∀ e ∈ range (w+u+1),
      top a c e ≠ w+u → |weight T C a c e| ≤ A * q^exponent w a c e)
    (last : ∀ a ∈ range (w+u+1), ∀ c ∈ range (w+u+1), ∀ e ∈ range (w+u+1),
      top a c e = w+u → |weight T C a c e| ≤ B*q^u * q^endExponent w u a c e) :
    triangles w b n r u q A B R := by
  rw [partition] at d
  refine ⟨masked w b n r (weight T C),d,?_,?_,?_⟩
  · intro a _ c _ e _ h
    by_contra bad
    exact h (by simp [masked,mark,bad])
  · intro a ha c hc e he ne
    apply le_trans _ (high a ha c hc e he ne)
    unfold masked mark
    split <;> simp
  · intro a ha c hc e he eq
    apply le_trans _ (last a ha c hc e he eq)
    unfold masked mark
    split <;> simp

#print axioms to_triangles

end YMCS.CloverTail.Wick

namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}

open YMCS.CloverTail.Wick
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (C : ℕ → E)
variable (A : Aligned S r hL g v P u w) (t : A.Path) (ht : 0 < τ) (q : t.Readings)
variable {n k : ℕ}

/-- Four explicit Wick identities. The terminal step is kept separate. -/
structure WickIdentities (b n k : ℕ) : Prop where
  outside : ∀ j ∈ (middle A.h.n w b)ᶜ, A.physicalFree t ht q j =
    finished T C (j.val+1) - finished T C j.val
  terminal : A.terminalCoeff t ht q = finished T C (w+u+1) - finished T C (w+u)
  memory : ∀ j ∈ middle A.h.n w b, A.memoryValue t ht q j n = inherited T C n j.val
  extra : ∀ j ∈ middle A.h.n w b, A.extraValue t ht q j k n =
    ∑ i ∈ Ico (j.val-n) j.val, transported T C k j.val i

theorem wick_remainder (hu : b ≤ u) (h : WickIdentities T C A t ht q b n k) :
    A.freeRemainder t ht q b n k = ∑ j ∈ range (w+u+1), atScale T C w b n k j := by
  have len : w+u = A.h.n+1 := (Nat.add_comm w u).trans A.length.symm
  have last : atScale T C w b n k (w+u) = A.terminalCoeff t ht q := by
    rw [atScale,if_pos (Or.inr (Nat.add_le_add_left hu w)),h.terminal]
  have inside : ∀ j ∈ middle A.h.n w b, atScale T C w b n k j.val =
      A.memoryValue t ht q j n + A.extraValue t ht q j k n := by
    intro j hj
    rw [h.memory j hj,h.extra j hj,atScale,if_neg]
    simp only [middle,mem_filter,mem_univ,true_and] at hj
    omega
  have outside : ∀ j ∈ (middle A.h.n w b)ᶜ, atScale T C w b n k j.val =
      A.physicalFree t ht q j := by
    intro j hj
    rw [h.outside j hj,atScale,if_pos]
    simp only [mem_compl,middle,mem_filter,mem_univ,true_and] at hj
    omega
  rw [sum_range_succ,last,len,← Fin.sum_univ_eq_sum_range,
    ← sum_add_sum_compl (middle A.h.n w b),sum_congr rfl inside,sum_congr rfl outside,
    sum_add_distrib,Aligned.freeRemainder,Aligned.gaussianRemainder,Aligned.complement]
  ring

#print axioms wick_remainder
end YMCS.Torus.ParityClover.Grid
end
