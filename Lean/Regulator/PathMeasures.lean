import PathUniform
import LayerGauge
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
open scoped Matrix.Norms.L2Operator
open YMCS.SpectralRows
variable {θ s : ℝ} {F : Kernel (fine l M)}

open WilsonFree.Layers
variable {X Y : Mat l M} {G : Kernel (fine l M)}


abbrev model (M : Shape) (F : Kernel (fine l M)) : Mat l M := embed _ F

lemma model_add (F G : Kernel (fine l M)) :
    model M (F+G) = model M F + model M G := by
  ext a b
  simp [model,embed]

lemma model_sub (F G : Kernel (fine l M)) :
    model M (F-G) = model M F - model M G := by
  ext a b
  simp [model,embed]

lemma model_mul (F G : Kernel (fine l M)) :
    model M (F*G) = model M F * model M G :=
  map_mul (algebraMap ℂ (WilsonFree.Series (AngleSlot M))).mapMatrix F G

lemma model_one (l : ℕ+) (M : Shape) :
    model M (1 : Kernel (fine l M)) = 1 :=
  (algebraMap ℂ (WilsonFree.Series (AngleSlot M))).mapMatrix.map_one

lemma model_scale (F : Kernel (fine l M)) (u : ℝ) :
    model M (u • F) = u • model M F := by
  ext i j
  simp only [model,embed,Matrix.map_apply,Matrix.smul_apply,← Complex.coe_smul u,
    Algebra.algebraMap_eq_smul_one,smul_eq_mul,mul_smul]

structure BoundAt (h : 0 < r) (t K : ℝ) (X : Mat l M) (F : Kernel (fine l M)) : Prop where
  nn : 0 ≤ K
  whole : Rows (geo l M h) X K
  flat : Rows (geo l M h) (model M F) K
  change : Rows (geo l M h) (X-model M F) (K*t)

lemma rows_diff (a : Rows (geo l M h) X K) (b : Rows (geo l M h) Y C) :
    Rows (geo l M h) (X-Y) (K+C) := by
  rw [sub_eq_add_neg]
  exact KernelRows.pair a (KernelInverse.negate b)
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
