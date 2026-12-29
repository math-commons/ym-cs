import RegularChart

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate
namespace YMCS.Torus.Vacuum.Germ
open Prediction LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma compact_mean {J : Type} [Fintype J] (y : Site M)
    (w : J → ℂ) (hw : ∑ j, w j = 1) (p : J → List Dir) (b : List Dir)
    {U : E → Field M} (h : FieldAt U x) (z : U x = 1) (i j : Color) :
    ContDiffAt ℝ ω (fun a => prediction (U a) y w p b i j) x := by
  let A (a : E) := avg w (fun r => ((links (U a)).along y (p r)).val)
  have ho : A x = 1 := by
    ext u v
    simp only [A,avg,of_apply,z,along_identity,show (1:SU).val = (1:Block) from rfl,
      ← sum_mul,hw,one_mul]
  have m : ∀ u v, ContDiffAt ℝ ω (fun a => A a u v) x := by
    intro u v
    exact ContDiffAt.sum (s := univ) (f := fun r a =>
      w r * ((links (U a)).along y (p r)).val u v)
      fun r _ => contDiffAt_const.mul (h.path y (p r) u v)
  exact projection m (by norm_num [ho,Prediction.size])
    (fun a => ((links (U a)).along y b).val) i j

theorem FieldAt.predictor {U : E → Field (Cells.fine l M)} (h : FieldAt U x)
    (z : U x = 1) : FieldAt (fun a => predict l M (U a)) x := by
  rintro ⟨y,a⟩
  exact compact_mean (Cells.start l y) (Cells.grid l M).w (Cells.grid l M).sum
    (fun r => Cells.walks l r ++ (TreeQuotient.segment a l.val ++
      TreeQuotient.rev (Cells.walks l r))) (TreeQuotient.segment a l.val) h z

theorem analytic_distance {U : E → Field (Cells.fine l M)} {V : E → Field M}
    (h : FieldAt U x) (z : U x = 1) (k : FieldAt V x) :
    ContDiffAt ℝ ω (fun a => distance l M (U a) (V a)) x := by
  unfold distance
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun y _ => ?_
  exact ((k (y,i)).mul ((h.predictor z) (y,i)).rev).loss

theorem analytic_charge {U : E → Field (Cells.fine l M)} {V : E → Field M}
    (h : FieldAt U x) (z : U x = 1) (k : FieldAt V x) (β τ : ℝ)
    {A : Field (Cells.fine l M) → ℝ} (r : Regular A) :
    ContDiffAt ℝ ω (fun a => charge l M β τ A (V a) (U a)) x :=
  (r.eval h z).add (contDiffAt_const.mul (analytic_distance h z k))

end
end YMCS.Torus.Vacuum.Germ
