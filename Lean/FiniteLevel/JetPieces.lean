import JetGrade
/-!
# Reading the homogeneous pieces of the input action and marks
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin n ↪ ι) (hit : Support V j tag)

def part (t : Option (Fin n)) (d : ℕ) (X : ι → Colour.Triple) :=
  ∑' a, if V.p a = d then item V (twice P s) tag v t X a else 0

def U (d : ℕ) := part V P tag v s none d

def Y (i : Fin n) (d : ℕ) := part V P tag v s (some i) d

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma Y_two (i : Fin n) : Y V P tag v s i 2 = quadField V P tag v s i := by
  funext X
  apply tsum_congr
  intro a
  simp only [item,quad]
  by_cases e : tag a = some i <;> simp [e,ite_mul]

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma sample_vertex (hv : ∀ a, ‖v a‖ ≤ 1) (d : ℕ) (a : α) (X : ι → Colour.Triple) :
    sample (grade V tag) (character v hv) d ((label V).term (twice P s) X a) =
      if V.p a - (if tag a = none then 0 else 2) = d then
        v a * V.term (twice P s) X a else 0 := by
  simp only [Input.term,label,map_smul,sample_atom,grade_single,Occurrence.point]
  split_ifs <;> simp only [smul_zero,mul_smul_comm]
  all_goals rfl

include row hv

lemma sample_action (d : ℕ) (X : ι → Colour.Triple) :
    sample (grade V tag) (character v hv) d (field V (twice P s) tag none X) =
      U V P tag v s d X := by
  rw [← ((sample (grade V tag) (character v hv) d).hasSum (collected V _ tag row none X)).tsum_eq]
  apply tsum_congr
  intro a
  by_cases e : tag a = none <;>
    simp [letter,item,e,sample_vertex V P tag v s hv]

lemma action_zero (X : ι → Colour.Triple) :
    sample (grade V tag) (character v hv) 0 (field V (twice P s) tag none X) = 0 := by
  rw [sample_action V P tag v s row hv]
  apply tsum_zero_of
  exact fun a => if_neg (Nat.ne_of_gt (V.pos a))

theorem sample_mark (q : Quiet V tag v) (i : Fin n) (d : ℕ) (X : ι → Colour.Triple) :
    sample (grade V tag) (character v hv) d (mark V P tag s i X) = Y V P tag v s i (2+d) X := by
  unfold mark
  rw [← ((sample (grade V tag) (character v hv) d).hasSum (collected V _ tag row (some i) X)).tsum_eq]
  apply tsum_congr
  intro a
  by_cases e : tag a = some i
  · rw [letter,item,if_pos e,if_pos e,sample_vertex V P tag v s hv,if_neg (show tag a ≠ none by simp [e])]
    by_cases l : V.p a = 1
    · rcases q a (by simp [e]) l with h|h <;> simp only [Input.term,h,smul_zero,mul_zero,zero_mul,ite_self]
    have u := V.pos a
    split_ifs <;> first | rfl | omega
  simp [letter,item,e]

#print axioms sample_action
#print axioms sample_mark
end YMCS.Curvature.Jet.Response
end
