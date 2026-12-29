import GibbsPrices
import PatchLaw
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Vertices Conditioning Function
variable {I J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input I α E ℂ) (P : Parameters) (v : α → ℂ)
    {N b R : ℝ} {A : Cover I J N}

def atom (a : α) (x : I → E) := (v a * V.term P x a).re

def read (R : ℝ) (a : α) (x : I → E) (j : Fin (V.d a)) :=
  V.coord a j (x (V.loc a j)) / R

structure Coordinates [NormedSpace ℝ E] : Prop where
  lip : ∀ a j x y, |V.coord a j x - V.coord a j y| ≤ dist x y
  middle : ∀ a j x y, V.coord a j (mid y x) = (V.coord a j x+V.coord a j y)/2

lemma read_unit (r : 0 < R) (a : α) {x : I → E} (hx : x ∈ box I R) (j) :
    |read V R a x j| ≤ 1 := by
  rw [read,abs_div,abs_of_pos r,div_le_iff₀ r,one_mul]
  simpa only [Real.norm_eq_abs] using
    (V.unit a j (x (V.loc a j))).trans (by simpa using hx (V.loc a j))

lemma expand_atom (r : 0 < R) (q : R ≤ P.δ/P.t)
    (a : α) {x : I → E} (hx : x ∈ box I R) :
    atom V P v a x = amplitude V P v R a * ∏ j, read V R a x j := by
  have l (i : I) : Input.clip P (x i) = x i :=
    if_pos (show ‖x i‖ ≤ P.δ/P.t from by simpa using (grow hx q) i)
  simp only [atom,Input.term,l,Complex.real_smul]
  rw [mul_left_comm,Complex.re_ofReal_mul]
  unfold amplitude read
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  field_simp

variable [DecidableEq I]

lemma untouched {i : I} (a : α) (n : i ∉ V.S a) (x : I → E) (z : E) :
    atom V P v a (update x i z) = atom V P v a x := by
  have e (j) : update x i z (V.loc a j) = x (V.loc a j) :=
    update_of_ne (fun h : V.loc a j = i => n (h ▸ V.incl a j)) _ _
  simp only [atom,Input.term,e]

lemma parallelogram (R : ℝ) (a : α) (x : I → E)
    {i k : I} (n : i ≠ k) (z w : E) (j) :
    read V R a (update (update x k w) i z) j - read V R a (update x i z) j =
    read V R a (update x k w) j - read V R a x j := by
  unfold read
  by_cases e : V.loc a j = i
  · simp [e,n]
  simp [e]

variable [NormedSpace ℝ E] {V}

lemma Coordinates.change (t : Coordinates V) (r : 0 < R) (a : α) (x : I → E)
    (i : I) (z : E) (j) :
    |read V R a (update x i z) j - read V R a x j| ≤ dist z (x i)/R := by
  by_cases e : V.loc a j = i
  · rw [read,read,e,update_self,← sub_div,abs_div,abs_of_pos r]
    exact div_le_div_of_nonneg_right (t.lip _ _ _ _) r.le
  rw [read,read,update_of_ne e,sub_self,abs_zero]
  positivity

lemma Coordinates.midpoint (t : Coordinates V) (R : ℝ) (a : α)
    (x : I → E) (i : I) (z w : E) (j) :
    read V R a (update x i z) j - read V R a (update x i (mid w z)) j =
    read V R a (update x i (mid w z)) j - read V R a (update x i w) j := by
  by_cases e : V.loc a j = i
  · simp only [read,e,update_self,t.middle]
    ring
  simp [read,e]

lemma Coordinates.half (t : Coordinates V) (r : 0 < R) (a : α)
    (x : I → E) (i : I) (z w : E) (j) :
    |read V R a (update x i (mid w z)) j - read V R a (update x i w) j| ≤ dist z w/R := by
  have l := t.change r a (update x i w) i z j
  rw [update_idem,update_self] at l
  have h := t.midpoint R a x i z w j
  obtain ⟨u,v⟩ := abs_le.mp l
  exact abs_le.mpr ⟨by linarith only [u,h,div_nonneg (dist_nonneg (x := z) (y := w)) r.le],
    by linarith only [v,h,div_nonneg (dist_nonneg (x := z) (y := w)) r.le]⟩

end YMCS.Gibbs
end
