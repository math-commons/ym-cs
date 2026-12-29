import SeriesGerm
open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees.HighLine
noncomputable section
open AbsoluteSeries AbsoluteComposition Evaluation MeanSeries
open Torus.Vacuum.Slice.ScoreRows.Propagation
variable {I J : Type} (x : I → ℝ) (u : J → ℝ) (hx : Box x) (hu : Box u)

def line : I ⊕ J → Series Unit :=
  Sum.elim (fun i => letter () (x i)) (fun j => atom 0 (u j))

include hx hu in
lemma bound (i) : ‖line x u i‖ ≤ 1 := by
  rcases i with i|i
  · simpa only [line,Sum.elim_inl,letter,norm_atom,Complex.norm_real,Real.norm_eq_abs]
      using hx i
  · simpa only [line,Sum.elim_inr,norm_atom,Complex.norm_real,Real.norm_eq_abs]
      using hu i

variable (a : Unit → ℝ) (ha : Box a)
include ha hx in
lemma scaled : Box (a () • x) := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_one₀ (ha _) (abs_nonneg _) (hx _)

include ha hx hu in
lemma joined : Box (Sum.elim (a () • x) u) := by
  rintro (i|j)
  · exact scaled x hx a ha i
  · exact hu j

lemma along (F : Series (I ⊕ J)) :
    evaluate (unitPoint a ha) (subst F (line x u)) =
      evaluate (unitPoint _ (joined x u hx hu a ha)) F := by
  let v := unitPoint a ha
  let w := unitPoint _ (joined x u hx hu a ha)
  have r (i) : evaluate v (line x u i) = w.atM (Finsupp.single i 1) := by
    dsimp only [w,unitPoint]
    rw [Occurrence.point]
    rcases i with i|i
    · simp [line,v,letter_eval]
    · change test v (atom 0 (u i)) = _
      rw [basis_eval,v.zero,one_mul]
      rfl
  have s := (test v).hasSum (exists_action _ (bound x u hx hu) F).1.hasSum
  have t := (test w).hasSum (AbsoluteSeries.reconstruct F)
  exact s.unique (t.congr_fun fun m => reads F _ v w r m)

end
end YMCS.Degrees.HighLine
