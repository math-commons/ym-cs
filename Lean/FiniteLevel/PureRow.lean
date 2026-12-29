import PureAction
/-!
# One weighted estimate for the actual curl and its three first differences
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

structure Bounds (X : Site M → ℝ) (v : Row M) (U V : ℝ) : Prop where
  curl : ∀ x, |diff v x| ≤ U * X (feet x)
  first : ∀ u x, |increment v u x| ≤ V * X (feet x)

lemma apply_cost {J : Type} [Fintype J] {a b w : J → ℝ} {H : ℝ}
    (q : ∑ i, |a i| * w i ≤ G) (p : 0 ≤ H) (h : ∀ i, |b i| ≤ H * w i) :
    |∑ i, a i*b i| ≤ H*G := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left q p))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

variable {v : Row M}

set_option maxHeartbeats 900000 in
theorem Bounds.face (w : Bounds X v U V) (a : Soft p X) (h : FaceForm p B G)
    (y : 0 ≤ V) (x : Face (fine l M)) :
    (l.val:ℝ)^2 * |diff (liftAt B v) x| ≤ (U + G*V) * X (parent l M (feet x)) := by
  obtain ⟨z,m,f,t,r⟩ := face_rule h v x
  have b (j : Change M) : |increment v j.1 j.2| ≤
      V * X (feet z) * pointCost p (feet z) (rootAt j) := by
    rw [mul_assoc]
    exact (w.first _ _).trans (mul_le_mul_of_nonneg_left (a.ratio _ _) y)
  have k := apply_cost (J:=Change M) (a:=m) (H:=V * X (feet z)) (w:=fun j => pointCost p (feet z) (rootAt j))
    (b:=fun j => increment v j.1 j.2) t (mul_nonneg y (a.positive _).le) b
  rw [← f,← abs_of_nonneg (show 0 ≤ (l.val:ℝ)^2 by positivity),← abs_mul,r]
  exact (abs_add_le _ _).trans ((add_le_add (w.curl _) k).trans_eq (by ring))

theorem Bounds.change (w : Bounds X v U V) (a : Soft p X) (h : DifferenceExtension B μ D)
    (y : 0 ≤ V) (r : p.s₂.r ≤ μ) (s : p.s₂.r ≤ 1) (t : Real.exp 3 * D / l.val ≤ 1/2)
    (u : Axis) (x : Face (fine l M)) :
    (l.val:ℝ)^2 * |increment (liftAt B v) u x| ≤ V/2 * X (parent l M (feet x)) := by
  let z := parent l M (feet x)
  have f := a.positive z
  obtain ⟨m,q,g⟩ := change_rule h v u x
  have b (j : Face M) : |increment v u j| ≤ V * X z * Real.exp 3 *
      Powers.penalty μ l (feet x) (feet j) := by
    rw [mul_assoc,mul_assoc]
    exact (w.first _ _).trans (mul_le_mul_of_nonneg_left
      ((a.ratio z _).trans (mul_le_mul_of_nonneg_left (price_at r s _ _) f.le)) y)
  have k := apply_cost (w:=fun j => Powers.penalty μ l (feet x) (feet j))
    (b:=fun j => increment v u j) q (by positivity) b
  rw [g]
  refine (mul_le_mul_of_nonneg_left k (by positivity : (0:ℝ) ≤ (l.val:ℝ)^2)).trans ?_
  calc
    _ = V * X z * (Real.exp 3 * D / l.val) := by field_simp
    _ ≤ V * X z * (1/2) := mul_le_mul_of_nonneg_left t (by positivity)
    _ = _ := by unfold z; ring

#print axioms apply_cost
#print axioms Bounds.face
#print axioms Bounds.change

end YMCS.Pure
