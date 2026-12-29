import PatchFinal

/-!
# Changing the chart root between two successive readings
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
variable {M N P : Shape} {i j d n : ℕ} {C D K q : ℝ}
variable {X : Atlas l N} {V : Views l N}
variable {x : Site M} {y : Site N} {f g : Field M → ℂ} {S : Field M → Field N}


def moveFactor (p : Setup l τ k) := Real.exp (p.s₂.r*3)

lemma move_pos (p : Setup l τ k) : 0 < moveFactor p := Real.exp_pos _

def LocalRead (p : Setup l τ k) (x : Site M) (C : ℝ) (f : Field M → ℂ) :=
  ∃ F, cost (siteCost p.s₂.r p.s₂.disk.data.pos.le x) F ≤ C ∧ FieldSeries p.t p.c f F

lemma LocalRead.sub (a : LocalRead p x C f) (b : LocalRead p x D g) :
    LocalRead p x (C+D) (fun U => f U - g U) := by
  obtain ⟨F,c,r⟩ := a
  obtain ⟨G,e,v⟩ := b
  refine ⟨F-G,(minus_cost _ _ _).trans (add_le_add c e),?_⟩
  intro u h z
  rw [map_sub,r u h z,v u h z]

abbrev subGrid (l : ℕ+) (N : Shape) (i : ℕ) := Cells.fine (dilation l i) N

lemma from_parent (p : Setup l τ k) (x : Site (subGrid l N n)) (F : Series (AngleSlot N)) :
    cost (rowCost p n N x) F ≤ moveFactor p *
      cost (siteCost p.s₂.r p.s₂.disk.data.pos.le (parent (dilation l n) N x)) F := by
  let h := p.s₂.disk.data.pos.le
  let a := dilation l n
  have v := Ward.Path.compare a (locate ∘ AnalyticHistory.tail (M:=N)) h (parent a N x) F
  unfold siteCost
  rw [v]
  refine (moveCost _ _ _ (corner a (locate (parent a N x))) _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (SpatialCost.nonneg _ _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((dist_comm _ _).le.trans (distance_corner a x)) h)

lemma common_parent (p : Setup l τ k) {x : Site (subGrid l N n)} {y : Site (subGrid l N i)}
    (h : parent (dilation l n) N x = parent (dilation l i) N y) (F : Series (AngleSlot N)) :
    cost (rowCost p n N x) F ≤ moveFactor p ^ 2 * cost (rowCost p i N y) F := by
  refine (from_parent p x F).trans ?_
  rw [h,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (shiftCost (dilation l i) (locate ∘ AnalyticHistory.tail)
    p.s₂.disk.data.pos.le y F) (move_pos p).le

#print axioms move_pos
#print axioms LocalRead.sub
#print axioms from_parent
#print axioms common_parent

end YMCS.Marked.XJ.Match.Compatible.LocalLift
