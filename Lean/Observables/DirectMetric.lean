import StepCriterion

/-!
# Moving one anchor in terminal units with a summable cost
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


def rateMove (p : Setup l τ k) (i : ℕ) (a : ℝ) :=
  Real.exp (p.s₂.r * a * unitScale l i)

lemma rate_pos (p : Setup l τ k) (i : ℕ) (a : ℝ) : 0 < rateMove p i a := Real.exp_pos _

lemma earlier_base (p : Setup l τ k) (i : ℕ) (N M : Shape)
    (h : M = Cells.fine l (subGrid l N i)) (b : Site N → Site M)
    (e : EndsAt l (i+1) b) (z : Site M) (y : Site (subGrid l N i))
    (v : ∀ a, (y a).val = (z a).val / l.val) (F : Series (AngleSlot N)) :
    cost (w (chainPosition l (i+1) b) p.s₂.disk.data.pos.le {inUnits l (i+1) z}) F ≤
      rateMove p i 3 * cost (rowCost p i N y) F := by
  subst M
  let a := Cells.start (dilation l i) (M:=N)
  have r : b = Cells.start l ∘ a := by
    have t := end_step (b₈:=a) (l:=l) (j:=i) (fun x j => start_val x j)
    funext x j
    exact ZMod.val_injective _ ((e x j).trans (t x j).symm)
  have m : y = parent l _ z := by
    funext j
    rw [parent,← v]
    simp
  have t : dist (inUnits l (i+1) z) (inUnits l (i+1) (Cells.start l y)) ≤ 3 * unitScale l i := by
    have q := distance_corner l z
    rw [dist_comm,Ward.Path.corner,scaled (Ward.Path.ratio_pos _).le,← m] at q
    rw [inUnits,inUnits,scaled (units_nonneg ..),unitScale_step,mul_assoc,mul_comm 3]
    exact mul_le_mul_of_nonneg_left q (units_nonneg ..)
  rw [r]
  refine (moveCost _ _ _ (inUnits l (i+1) (Cells.start l y)) _).trans (mul_le_mul ?_
    (le_of_eq ?_) (SpatialCost.nonneg _ _) (rate_pos ..).le)
  · unfold rateMove
    rw [mul_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t p.s₂.disk.data.pos.le)
  rw [SpatialCost.cost,SpatialCost.cost]
  apply tsum_congr
  intro u
  have q := (corner_isometry l i (subGrid l N i)).diam_image
    ({inUnits l i y} ∪ chainPosition l i a '' (u.support : Set (AngleSlot N)))
  rw [Set.image_union,Set.image_singleton,Set.image_image] at q
  change _ = (w (chainPosition l i a) p.s₂.disk.data.pos.le {inUnits l i y}).val u * _
  simp only [RowSubstitution.w]
  rw [← q]
  rfl

lemma prior_change (p : Setup l τ k) (z : Site (subGrid l N (i+1))) (F : Series (AngleSlot N)) :
    cost (rowCost p (i+1) N z) F ≤ rateMove p i 3 *
      cost (rowCost p i N (priorSite l N i z)) F :=
  earlier_base p i N _ (by funext j;exact PNat.eq (lattice_step l N i j))
    (Cells.start (dilation l (i+1))) (fun x j => start_val x j) z _ (prior_val z) F

#print axioms rate_pos
#print axioms earlier_base
#print axioms prior_change

end YMCS.Marked.XJ.Match.Compatible.LocalLift
