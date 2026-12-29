import StepAtoms

/-!
# An explicit norm for coefficients of the three readings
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

def bareFee (p : Setup l τ k) := Real.exp (p.s₂.r*(2*3)) * 128

lemma bare_series (h : Narrow l p.t) (x : Site M) (i j : Axis) (a b : Color) :
    LocalRead p x (bareFee p) (fun U => (Torus.face U x i j).val a b) := by
  have u : PathPoly (nearLinks x) 2 128 (fun U => Torus.face U x i j) := by
    have t := leaf_poly x i j false false (by norm_num : (0:ℝ) ≤ 2)
    norm_num [Torus.leaf,Torus.path,Torus.back] at t
    exact t
  have v := (le_mul_of_one_le_left (half_pos p.pos).le
    (by exact_mod_cast l.pos : (1:ℝ) ≤ l.val)).trans h
  have e := u a b
  let φ := anglePlace M
  have bound : ∀ e j k, ‖positive φ (p.t/2) e j k‖ ≤ 2 := fun e =>
    near_link (exp_near _ (gen_bound (φ e) (half_pos p.pos).le) (by linarith only [v]))
      (by linarith only [v])
  obtain ⟨X,b',r⟩ := e.series (by norm_num) (positive φ (p.t/2)) (fun e _ => bound e)
  let q : AngleSlot M → _ := locate ∘ AnalyticHistory.tail
  have g : AbsoluteComposition.Local X q (locate x) 3
      (onLinks φ (p.t/2) (fun U => (Torus.face U x i j).val a b)) := by
    refine ⟨fun u hu => r _ _ (fun e _ => positive_read φ _ u hu e),fun u w t => ?_⟩
    apply e.locality
    intro m y
    apply MeanSeries.agree
    intro c
    exact t (φ m c) (mem_filter.mp y).2
  have idrows (i : AngleSlot M) : cost (w q p.s₂.disk.data.pos.le {q i})
      (MeanSeries.letter i 1) ≤ 1 := by
    rw [MeanSeries.letter,atomCost]
    simp [RowSubstitution.w,Finsupp.support_single]
  obtain ⟨u,y,_⟩ := local_row q p.s₂.disk.data.pos.le (by norm_num) b' g idrows
  exact ⟨_,u,fun a _ t => y _ _ t (fun i => by rw [letter_eval,mul_one])⟩

lemma LocalRead.change (u : LocalRead p x C f) (y : Site M) :
    LocalRead p y (Real.exp (p.s₂.r * dist (locate y) (locate x))*C) f := by
  obtain ⟨F,c,z⟩ := u
  exact ⟨F,(moveCost _ _ _ (locate x) _).trans
    (mul_le_mul_of_nonneg_left c (Real.exp_pos _).le),z⟩

lemma LocalRead.enlarge (u : LocalRead p x C f) (h : C ≤ D) : LocalRead p x D f := by
  obtain ⟨F,c,z⟩ := u
  exact ⟨F,c.trans h,z⟩

def unitFee (p : Setup l τ k) :=
  max 1 (max (faceFee p) (Real.exp p.s₂.r * bareFee p + bareFee p))

theorem Sensor.cost (s : SingleChart p.t) (r : Narrow l p.t) (u : Sensor M) :
    LocalRead p u.base (unitFee p) (u.read p) := by
  cases u with
  | link x i a =>
    refine ⟨_,(coordinate_cost p x i a).trans (le_max_left ..),?_⟩
    intro v h b
    simp only [read,angleEntry,select_on s v h,letter_eval,mul_one]
  | face x i j a =>
    exact LocalRead.enlarge (face_series r x i j a) ((le_max_left ..).trans (le_max_right ..))
  | delta x i j a b u =>
    have z := ((bare_series r (x + Prediction.d _ u) i j a b).change x).sub
      (bare_series r x i j a b)
    refine z.enlarge ((add_le_add ?_ le_rfl).trans
      ((le_max_right ..).trans (le_max_right ..)))
    apply mul_le_mul_of_nonneg_right _ (by unfold bareFee;positivity)
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right p.s₂.disk.data.pos.le (WilsonFree.step_len ..))

#print axioms bare_series
#print axioms LocalRead.change
#print axioms LocalRead.enlarge
#print axioms Sensor.cost

end YMCS.Marked.XJ.Match.Compatible.LocalLift
