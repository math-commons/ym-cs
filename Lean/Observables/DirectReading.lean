import DirectMetric

/-!
# Anchored Taylor estimates for linear combinations of readings
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q H G : ℝ}
variable {X : Atlas l N} {V : Views l N} {B : Moves l N}
variable {x : Site M} {f g : Field N → ℂ}
variable {s : Sensor M} {y : Site (subGrid l N i)} {u : Sensor (subGrid l N i)}
variable {z : Site (subGrid l N (i+1))} {o : Sensor (subGrid l N (i+1))}


def PaysAt (p : Setup l τ k) (i : ℕ) (x : Site (subGrid l N i)) (f : Field N → ℂ) (C : ℝ) :=
  ∃ F, cost (rowCost p i N x) F ≤ C ∧ FieldSeries p.t p.c f F

lemma PaysAt.inc (a : PaysAt p i y f C) (h : C ≤ D) : PaysAt p i y f D := by
  obtain ⟨F,b,c⟩ := a
  exact ⟨F,b.trans h,c⟩

lemma PaysAt.same (a : PaysAt p i y f C) (h : ∀ U, InPatch p U → f U = g U) :
    PaysAt p i y g C := by
  obtain ⟨F,b,c⟩ := a
  exact ⟨F,b,chart_equal c h⟩

lemma PaysAt.add (a : PaysAt p i y f C) (b : PaysAt p i y g D) :
    PaysAt p i y (fun U => f U + g U) (C+D) := by
  obtain ⟨F,c,e⟩ := a
  obtain ⟨T,h,v⟩ := b
  exact ⟨F+T,(addCost ..).trans (add_le_add c h),fun t x w => by rw [map_add,e t x w,v t x w]⟩

lemma PaysAt.mul (a : PaysAt p i y f C) (c : ℂ) :
    PaysAt p i y (fun U => c * f U) (‖c‖*C) := by
  obtain ⟨F,b,e⟩ := a
  refine ⟨AbsoluteSeries.atom 0 c * F,?_,fun t z h => ?_⟩
  · refine (RowSubstitution.attach _ _ (Set.mem_singleton _) _ _).trans ?_
    rw [atomCost]
    have r {J Q : Type} [PseudoMetricSpace Q] [Finite Q] (p : J → Q) {μ : ℝ} (h : 0 ≤ μ)
        (x : Q) : (w p h {x}).val 0 = 1 := by simp [RowSubstitution.w,Metric.diam_singleton]
    rw [r,one_mul]
    exact mul_le_mul_of_nonneg_left b (norm_nonneg _)
  rw [map_mul,e t z h]
  change Evaluation.test _ _ * _ = _
  rw [basis_eval,(unitPoint _ _).zero,one_mul]

lemma PaysAt.real (a : PaysAt p i y f C) (b : 0 ≤ D) :
    PaysAt p i y (fun U => D • f U) (D*C) := by
  obtain ⟨F,c,e⟩ := a
  exact ⟨_,by rw [scaleCost,abs_of_nonneg b];exact mul_le_mul_of_nonneg_left c b,chart_scale e D⟩

lemma sum_paid {ι : Type} [Fintype ι] {f : ι → Field N → ℂ} {w : ι → ℝ}
    (h : ∀ j, PaysAt p i y (f j) (w j)) :
    PaysAt p i y (fun U => ∑ j, f j U) (∑ j, w j) := by
  choose F b e using h
  refine ⟨_,(sumCost _ univ F).trans (sum_le_sum (fun j _ => b j)),?_⟩
  intro u v z
  rw [map_sum]
  exact sum_congr rfl (fun j _ => e j u v z)

lemma PaysAt.move (a : PaysAt p i y f C) (x : Site (subGrid l N i)) :
    PaysAt p i x f (rateMove p i (dist (locate x) (locate y))*C) := by
  obtain ⟨F,c,e⟩ := a
  refine ⟨F,(moveCost _ _ _ (inUnits l i y) _).trans ?_,e⟩
  unfold rateMove
  rw [inUnits,inUnits,scaled (units_nonneg ..),mul_comm (unitScale l i),← mul_assoc]
  exact mul_le_mul_of_nonneg_left c (Real.exp_pos _).le

lemma PaysAt.next (a : PaysAt p i (priorSite l N i z) f C) :
    PaysAt p (i+1) z f (rateMove p i 3*C) := by
  obtain ⟨F,c,e⟩ := a
  exact ⟨F,(prior_change p z F).trans (mul_le_mul_of_nonneg_left c (rate_pos ..).le),e⟩

#print axioms PaysAt.inc
#print axioms PaysAt.same
#print axioms PaysAt.add
#print axioms PaysAt.mul
#print axioms PaysAt.real
#print axioms sum_paid
#print axioms PaysAt.move
#print axioms PaysAt.next

end YMCS.Marked.XJ.Match.Compatible.LocalLift
