import PathCenters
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

variable (g : Range l h t)

variable (z : Leg l M)


variable (v : InputValue M)
lemma plus_value (A B : Mat l M) : ev v (A+B) = ev v A + ev v B :=
  map_add (evaluate v).mapMatrix A B

lemma minus_value (A B : Mat l M) : ev v (A-B) = ev v A - ev v B :=
  map_sub (evaluate v).mapMatrix A B

lemma one_value (l : ℕ+) : ev v (1 : Mat l M) = 1 := (evaluate v).mapMatrix.map_one

lemma scale_value (u : ℝ) (A : Mat l M) : ev v (u • A) = u • ev v A := by
  ext i j
  simp only [ev,Matrix.map_apply,Matrix.smul_apply,map_smul]

lemma pow_value (A : Mat l M) (n : ℕ) : ev v (A ^ n) = ev v A ^ n :=
  map_pow (evaluate v).mapMatrix A n

lemma model_value (F : Kernel (fine l M)) : ev v (model M F) = F := ev_embed _ _

include g in
lemma hop_value {y : Vacuum.Space (fine l M)}
    (u : WilsonFree.Reads (boundary l M (travelRadius t) t) v y) (i : Axis) :
    ev v (liftHop l M t i) = WilsonFree.kernel (WilsonFree.chart (travelRadius t) y) i := by
  rw [liftHop,plus_value,model_value,noise]
  have e := eval_pair (TwoFields.corners l M) h.le (show 0 ≤ travelRadius t from (mul_pos breadth_pos g.pos).le)
    g.cap (funds h g M) u i
  rw [e,add_sub_cancel]

lemma line_value (V : Field (fine l M)) (a : ∀ i, ev v (liftHop l M t i) = WilsonFree.kernel V i)
    (u : ℝ) : ev v (line (startAt z t) (slope z t) u) = z.atTime V u := by
  rw [← affine]
  simp only [line,startAt,slope,wide,plus_value,minus_value,scale_value,pow_value,eval_mul,
    one_value,model_value,a,flatStart,flatSlope,Leg.wide,Leg.longitudinal]
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
