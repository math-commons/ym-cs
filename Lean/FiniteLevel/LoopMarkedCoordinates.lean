import LoopMarkedDomain

/-!
# Direct evaluation of the incoming series in the conditional coordinates
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {l : ℕ+} {M : Shape} {n : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (a : K → Point (fine l M) 1)
    (S T : K → TwoFields.Mixed l M J)
    (F : Fin n → Series K) (q : Fin n → Site (fine l M))
    (R : Series K) (o : Site (fine l M))
open YMCS.Evaluation YMCS.Occurrence
variable {I : Type} (A : I → Set J) (B : I → Set K)
    (z : ∀ i j, e j ∉ A i)

def UnitRows : Prop := ∀ i, cost
  (RowSubstitution.w (TwoFields.mark p) (angleRate l hσ) {a i}) (S i) ≤ 1

theorem Allows.grants (g : Allows p hσ a S ξ) : UnitRows p hσ a S := g.unit p hσ a S

def rowAt (v : Slot l M → ℝ) (x : J → ℂ) : K → ℂ := fun i => ev (TwoFields.combined v x) (S i)

def Coordinated : Prop :=
  ∀ i v x, rowAt S v (mask (A i) x) = mask (B i) (rowAt S v x)

def increment (v : Slot l M → ℝ) (x : J → ℂ) (R : Series K) : ℂ :=
  ev (rowAt S v x) R - ev (rowAt S 0 x) R

lemma disk_row (w : UnitRows p hσ a S)
    (v : Slot l M → ℝ) (x : J → ℂ) (hv : ∀ i, |v i| ≤ 1) (hx : disk x) :
    disk (rowAt S v x) :=
  fun i => (contract (TwoFields.point v x hv hx) (S i)).trans
    ((boundNorm _ _).trans (w i))

lemma ev_row (w : UnitRows p hσ a S)
    (v : Slot l M → ℝ) (x : J → ℂ) (hv : ∀ i, |v i| ≤ 1) (hx : disk x) :
    evaluate (TwoFields.point v x hv hx) (subst R S) = ev (rowAt S v x) R := by
  have hy := disk_row p hσ a S w v x hv hx
  exact AbsoluteComposition.eval (TwoFields.mark p) (angleRate l hσ) Set.univ a R S
    (fun _ => Set.mem_univ _) (w) (TwoFields.point v x hv hx)
    (character (rowAt S v x) hy) (fun i => (Occurrence.point _ hy i).symm)

lemma high_unit (src : ExactSource s E t b ε δ G)
    (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1 := by
  obtain ⟨hε,_,d⟩ := physical_disc src
  have y := high_ball (positive_high s) hε zero_lt_one (by rwa [one_mul]) ((box_balls X).mp h)
  exact fun i => (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm _ _).trans y)

lemma increment_actual (src : ExactSource s E t b ε δ G) (w : UnitRows p hσ a S)
    (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε)) (x : J → ℂ) (hx : disk x) :
    BoundMarks.value s ε X x (subst R S) =
      increment S (highArgument (scaleHigh s) ε X) x R := by
  rw [joint_live s ε X x hx (high_unit src X h),ev_row p hσ a S R w,ev_row p hσ a S R w]
  rfl

lemma increment_sum (w : UnitRows p hσ a S)
    (v : Slot l M → ℝ) (x : J → ℂ) (hv : ∀ i, |v i| ≤ 1) (hx : disk x) :
    increment S v x (∑ i, F i) = ∑ i, increment S v x (F i) := by
  unfold increment
  simp only [ev_eq _ (disk_row p hσ a S w v x hv hx),ev_eq _ (disk_row p hσ a S w 0 x
    (by simp) hx),map_sum,sum_sub_distrib]

lemma increment_cut (c : Coordinated S A B) (i : I) (v : Slot l M → ℝ) (x : J → ℂ) :
    increment S v x (cut (B i) R) = increment S v (mask (A i) x) R := by
  rw [increment,increment,ev_cut,ev_cut,c i,c i]

lemma increment_touch (w : UnitRows p hσ a S) (c : Coordinated S A B) (i : I)
    (v : Slot l M → ℝ) (x : J → ℂ) (hv : ∀ i, |v i| ≤ 1) (hx : disk x) :
    increment S v x (touch (B i) R) =
      increment S v x R - increment S v (mask (A i) x) R := by
  unfold increment
  rw [ev_touch _ _ (disk_row p hσ a S w v x hv hx),ev_touch _ _ (disk_row p hσ a S w 0 x
    (by simp) hx),c i,c i]
  ring

#print axioms Allows.grants
#print axioms ev_row
#print axioms increment_actual
#print axioms increment_sum
#print axioms increment_cut
#print axioms increment_touch
end YMCS.Torus.WilsonLoop.Marked
