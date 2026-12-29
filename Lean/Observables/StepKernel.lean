import StepWeights

/-!
# From weighted matrix rows to the analytic bounds on the actual readings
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

variable {B : Moves l N} {G : Field N → ℂ} {m : ℕ} {vac : Prop}
variable {u : Site (subGrid l N n)} {z : RootsAt l N} {R : Reports l N}

open YMCS.Torus.Prediction
open YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation
variable {v : AngleSlot M → ℝ} {A : ℝ → AngleSlot M → ℝ}


lemma LocalRead.mul (h : LocalRead p x C f) (c : ℂ) :
    LocalRead p x (‖c‖*C) (fun U => c * f U) := by
  obtain ⟨F,a,z⟩ := h
  refine ⟨AbsoluteSeries.atom 0 c * F,?_,fun t b e => ?_⟩
  · refine (RowSubstitution.attach _ _ (Set.mem_singleton _) _ _).trans ?_
    rw [atomCost]
    have r : (siteCost p.s₂.r p.s₂.disk.data.pos.le x).val 0 = 1 := by
      simp [siteCost,RowSubstitution.w]
    unfold siteCost at r
    rw [r,one_mul]
    exact mul_le_mul_of_nonneg_left a (norm_nonneg _)
  rw [map_mul,z t b e]
  change Evaluation.test _ _ * _ = _
  rw [basis_eval,(unitPoint _ _).zero,one_mul]

lemma LocalRead.total {ι : Type} [Fintype ι] {g : ι → Field M → ℂ} {w : ι → ℝ}
    (h : ∀ i, LocalRead p x (w i) (g i)) :
    LocalRead p x (∑ i, w i) (fun U => ∑ i, g i U) := by
  choose F c e using h
  refine ⟨_,(sumCost _ univ F).trans (sum_le_sum (fun i _ => c i)),?_⟩
  intro u b v
  rw [map_sum]
  exact sum_congr rfl (fun i _ => e i u b v)

structure Coefficients (M : Shape) where
  count : ℕ
  index : Fin count → Sensor M
  weight : Fin count → ℂ

def Coefficients.size (p : Setup l τ k) (x : Site M) (r : Coefficients M) :=
  ∑ i, ‖r.weight i‖ * Real.exp (p.s₂.r * dist (locate x) (locate (r.index i).base))

def Coefficients.read (p : Setup l τ k) (r : Coefficients M) (U : Field M) :=
  ∑ i, r.weight i * (r.index i).read p U

def Coefficients.symbol (p : Setup l τ k) (r : Coefficients M) (v : AngleSlot M → ℝ) :=
  ∑ i, r.weight i * (r.index i).linear p v

def Coefficients.closed (r : Coefficients M) := ∀ i, (r.index i).closed

theorem Coefficients.bound (s : SingleChart p.t) (h : Narrow l p.t) (x : Site M)
    (r : Coefficients M) :
    LocalRead p x (r.size p x * unitFee p) (r.read p) := by
  unfold size
  rw [sum_mul]
  apply LocalRead.total
  intro i
  rw [mul_assoc]
  exact (((r.index i).cost s h).change x).mul _

lemma Coefficients.vanish (s : SingleChart p.t) (r : Coefficients M) : r.read p 1 = 0 := by
  simp [read,Sensor.identity s]

lemma Coefficients.flat (p : Setup l τ k) {r : Coefficients M} (h : r.closed) :
    ZeroIfFlat (r.read p) := by
  intro U b
  exact sum_eq_zero fun i _ => by rw [Sensor.flat p (h i) U b,mul_zero]

lemma Coefficients.jet (s : SingleChart p.t) (b : A 0 = 0) (h : HasDerivAt A v 0)
    (r : Coefficients M) :
    HasDerivAt (fun t => r.read p (expPoint p.t (A t))) (r.symbol p v) 0 :=
  HasDerivAt.fun_sum (u:=univ) (fun i _ => ((r.index i).jet s b h).const_mul (r.weight i))

#print axioms LocalRead.mul
#print axioms LocalRead.total
#print axioms Coefficients.bound
#print axioms Coefficients.vanish
#print axioms Coefficients.flat
#print axioms Coefficients.jet

end YMCS.Marked.XJ.Match.Compatible.LocalLift
