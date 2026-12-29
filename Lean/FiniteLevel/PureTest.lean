import PureChain
/-!
# Testing all stationary derivatives on exponentially growing link inputs
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Pure

open YMCS YMCS.Descent
open Filter Topology Finset Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows Torus.Vacuum.Slice.ScoreRows.Propagation
open Conversion Assembly Assembly.Inputs Assembly.Moving Assembly.Criterion Assembly.Smoothing.MatrixData
open YMCS.ImplicitRows YMCS.SpatialCost YMCS.RowSubstitution
open scoped Classical
variable {l : ℕ+} {M N : Shape}
    {β τ ρ r a K R D D₀ δ σ b J L₀ t : ℝ}
    {h : 0 < r} {ha : 0 < a}
    {C : Schur.Cov (fine l M)} {F : Torus.Field (fine l M) → ℝ}
    {n : ℕ}



open YMCS.Ward.Path YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers
open YMCS.Descent.First YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {k : ℤ} {p : Setup l τ k} {μ : ℝ} {B : Branch l M β τ F}
  {X : Site M → ℝ} {U V G : ℝ}

open Real

lemma Soft.hop (a : Soft p X) (s : p.s₂.r ≤ 1) (x : Site M) (i : Axis) :
    X (x+Prediction.d M i) ≤ exp 1 * X x := by
  rw [mul_comm]
  refine (a.ratio x _).trans (mul_le_mul_of_nonneg_left ?_ (a.positive _).le)
  apply exp_le_exp.mpr
  have t := (actualGrid M).hop x i
  rw [dist_comm] at t
  exact (mul_le_of_le_one_left dist_nonneg s).trans t

variable {v : Row M} {w : Row N} {Y : Site N → ℝ}

theorem seed (a : Soft p X) (s : p.s₂.r ≤ 1)
    (h : ∀ i, |v i| ≤ X (AnalyticHistory.tail i)) :
    Bounds X v (2+2*exp 1) ((2+2*exp 1)*(1+exp 1)) := by
  have one (z : Face M) : |diff v z| ≤ (2+2*exp 1)*X (feet z) := by
    rcases z with ⟨⟨⟨x,i⟩,c⟩,j⟩
    change |v ((x,i),c) + v ((x+Prediction.d M i,j),c) -
        v ((x+Prediction.d M j,i),c) - v ((x,j),c)| ≤ (2+2*exp 1)*X x
    have hi : |v ((x+Prediction.d M i,j),c)| ≤ exp 1*X x :=
      (h _).trans (a.hop s x i)
    have hj : |v ((x+Prediction.d M j,i),c)| ≤ exp 1*X x :=
      (h _).trans (a.hop s x j)
    have fi : |v ((x,i),c)| ≤ X x := h _
    have fj : |v ((x,j),c)| ≤ X x := h _
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := add_le_add (abs_sub _ _) fj
      _ ≤ _ := add_le_add (add_le_add (abs_add_le _ _) hj) le_rfl
      _ ≤ _ := add_le_add (add_le_add (add_le_add fi hi) le_rfl) le_rfl
      _ = _ := by ring
  refine ⟨one,?_⟩
  intro u x
  have w := (one (shiftFace u x)).trans (mul_le_mul_of_nonneg_left
    (a.hop s (feet x) u) (by positivity))
  exact (abs_sub _ _).trans ((add_le_add w (one x)).trans_eq (by ring))

theorem Chain.cost (q : Chain l τ X v n Y w) (f : Family p μ D G)
    (a : Soft p X) (h : ∀ i, |v i| ≤ X (AnalyticHistory.tail i))
    (x : Face N) (u : Axis) :
    let U := 2+2*exp 1
    let V := U*(1+exp 1)
    |diff w x| ≤ ((U+2*G*V) / ((l.val:ℝ)^2)^n) * Y (feet x) ∧
    |increment w u x| ≤ V / ((l.val:ℝ)^2)^n / 2^n * Y (feet x) := by
  obtain ⟨e,b,c,r,y,t,k⟩ := q.run f a (seed a f.small h) (by positivity)
  have d := f.pos
  exact ⟨(r.curl x).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (by positivity : 0 ≤ 2*G*c)).trans t) (e.positive _).le),
    (r.first _ _).trans (mul_le_mul_of_nonneg_right k (e.positive _).le)⟩

#print axioms Soft.hop
#print axioms seed
#print axioms Chain.cost

end YMCS.Pure
