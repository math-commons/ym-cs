import LoopMarkedOriginPrice
/-!
# The joint spatial test from a weighted local multiplicity, with no volume or length factor
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
variable {σ : ℝ} (hσ : 0 ≤ σ)
    (q : Fin n → Site (fine l M))
    (o : Site (fine l M))
variable {N : Shape}

def occupancy (a : Fin n → Site N) (o : Site N) := (univ.filter fun i => a i = o).card

def siteFee (l : ℕ+) (σ : ℝ) := YMCS.RootCount.price 1 (σ*(1/l.val)) 0

lemma kernel_sum (hs : 0 < σ) (x : Free l M) :
    ∑ j, kernel σ x j ≤ siteFee l σ := by
  let f (j : Site (fine l M)) := ((0:Fin 1),Ward.Path.offset x.val.1 j)
  have a : Function.Injective f := fun i j h => WilsonFree.offset_inj _ (Prod.mk.inj h).2
  let d (j : Site (fine l M)) := dist (locate x.val.1) (locate j)
  have h := YMCS.RootCount.shells (μ := σ*(1/l.val)) (c := 0) (by positivity) d f a (by
    intro j s
    unfold d
    rw [add_zero,dist_comm]
    exact (actualGrid (fine l M)).axis _ _ _)
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro j _
  rw [kernel,Slice.anchor,scaledSite,scaledSite,Ward.Path.scaled (by positivity)]
  unfold d
  congr 1
  ring

lemma count_hits (x : Free l M) :
    crowd σ q x = ∑ o, occupancy q o * kernel σ x o := by
  rw [crowd,← sum_fiberwise_of_maps_to' (t:=univ) (g:=q) (fun _ _ => mem_univ _) (kernel σ x)]
  simp [occupancy]

theorem crowd_bound (hs : 0 < σ) {w B : ℝ} (hb : 0 ≤ B)
    (h : ∀ o, (occupancy q o : ℝ) * w ≤ B) (x : Free l M) :
    crowd σ q x * w ≤ B * siteFee l σ := by
  rw [count_hits,Finset.sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (kernel_sum hs x) hb)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h i) (Real.exp_pos _).le

#print axioms kernel_sum
#print axioms count_hits
#print axioms crowd_bound
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

