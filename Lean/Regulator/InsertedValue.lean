import InsertedFamily

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

open YMCS.AnalyticHistory YMCS.OutputRow YMCS.Ward YMCS.Ward.Link
variable (X : Family (fine l M)) (R : LiftRows l M J)
    (h : accepts s q R) (z : Slot l M → ℝ) (v : J → ℂ)
    (hz : ∀ i, |z i| ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)

def pull (e : Value (Key l M J)) : InputValue (fine l M) :=
  character (fun i => evaluate e (R i)) (fun i =>
    (contract e (R i)).trans ((boundNorm _ _).trans (h i)))

lemma eval_link (e : Value (Key l M J)) (i : Link.Letter (fine l M)) :
    evaluate e (R i) = (pull s q R h e).atM (Finsupp.single i 1) :=
  (Occurrence.point (fun j => evaluate e (R j))
    (fun j => (contract e (R j)).trans ((boundNorm _ _).trans (h j))) i).symm

lemma eval_inserted (e : Value (Key l M J)) (x : Site (fine l M)) :
    evaluate e (subst (X x) R) = evaluate (pull s q R h e) (X x) :=
  AbsoluteComposition.eval (mark q) s.disk.data.pos.le Set.univ (locate ∘ tail)
    (X x) R (fun _ => Set.mem_univ _) h e _ (eval_link s q R h e)

def point (z : Slot l M → ℝ) (v : J → ℂ) (hz : ∀ i, |z i| ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) :=
  character (combined z v) (joint_unit hz hv)

theorem inserted_value (t : ℝ) :
    exponentAt (inserted X R) t (combined z v) (joint_unit hz hv) =
      AnalyticHistory.total X (pull s q R h (point z v hz hv)) -
      AnalyticHistory.total X (pull s q R h (point 0 v (by simp) hv)) := by
  simp only [exponentAt,Fintype.sum_sum_type,inserted,Sum.elim_inl,Sum.elim_inr,map_zero,mul_zero,sum_const_zero,
    zero_add,add_zero,surplus,pow_zero,Complex.ofReal_one,inv_one,one_mul]
  rw [AnalyticHistory.total,AnalyticHistory.total,← sum_sub_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  rw [← eval_inserted,← eval_inserted]
  exact read_strip z v hz hv _

lemma exponent_add (G F : Source l M J) (t : ℝ) (u : Slot l M ⊕ J → ℂ)
    (p : ∀ i, ‖u i‖ ≤ 1) :
    exponentAt (G + F) t u p = exponentAt G t u p + exponentAt F t u p := by
  simp [exponentAt,mul_add,sum_add_distrib]

end
end YMCS.Torus.Vacuum.Slice.TwoFields
