import TwinTransfer
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

def Backed (p : Setup l τ k) (γ D d A C F : ℝ) (M : Shape) (n : ℕ) (J : Laws M) :=
  ReadAt p γ D M F n J ∧
  ‖1-removed l k F n J*reducedZ p J‖ ≤ 2*exp (-(d/8*F)) ∧
  relativeMass l k M F n J.mass ≤
    exp (p.base + A*(Forest.count M/F^3) + C*(Forest.count M/F^3)*F) ∧
  ∃ I : Laws M, Run (source l k M F n) I J ∧ I.trace = (source l k M F n).trace ∧
    relativeMass l k M F n (I.sub (J.inner p.r₀)).mass ≤ 2*exp (-(d/8*F))

set_option maxHeartbeats 720000 in
lemma Restored.back (ht : 0 < τ) (f : p.B ≤ F) (g : 5 ≤ d/32*F)
    (out : ∀ {N} {W : Laws N} {I J : Laws M},
      Forest.ForwardHistory l τ p.r₀ p.r₀ k n F W I J →
      Run W I J → W.good → W.positive →
      (Forest.exterior M p.r₀).rare W I (d*F))
    (u : Restored p (p.dataAt γ D) M F n A C d) :
    ∃ J, Backed p γ D d A C F M n J := by
  obtain ⟨z,v,I,J,T,plan,m₁,e,i,j,_,_,_,live,zq,bal,tr,err,pay,_,_,sm,at₀,ad,_,rare⟩ := u
  subst M F
  have pos := zero_lt_one.trans_le (p.large.trans f)
  have read : ReadAt p γ D (z n).grid (z n).coupling n J :=
    ⟨(z n).action,path_of_prefix zq bal le_rfl plan⟩
  have r : Run (original z k) I J := live.1.run
  have o := rare _ (out (plan.chain ht ad) r (Laws.initial _ _ _) (Laws.actual_positive ..))
  have y := accurate_on_flat pos g tr err sm o
  have h := (Torus.strict_trace (inputGrid l n (z n).grid)
    (by positivity : 0 ≤ (z n).coupling*l.val^n) k).2.le
  have w := div_le_div_of_nonneg_right (I.inner_diff J p.r₀) h
  rw [add_div] at w
  rw [original,i,j] at r
  refine ⟨J,read,?_,pay,I,r,tr,by rw [two_mul]; exact w.trans (add_le_add err o)⟩
  rw [norm_sub_rev,reduced_formula,removed,div_mul_div_comm,mul_comm (J.a 1),
    mul_div_mul_right _ _ at₀.1,show d/8*(z n).coupling = 4*(d/32*(z n).coupling) by ring]
  have a := y.2.1
  rw [tr] at a
  exact a

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
