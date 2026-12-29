import PureWeight
/-!
# Exact contraction formulas on the unrotated tangent of a pure branch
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

def evaluateAt (v : Row M) : Row M →ₗ[ℝ] ℝ where
  toFun w := ∑ i, w i * v i
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' x y := by simp [mul_sum,mul_assoc]

def liftAt (B : Branch l M β τ F) (v : Row M) : Row (fine l M) :=
  fun i => evaluateAt v (unrotated B i)

def increment (v : Row M) (u : Axis) (z : Face M) :=
  diff v (shiftFace u z) - diff v z

lemma evaluate_diff (v : Row M) (w : AngleSlot N → Row M) (x : Face N) :
    evaluateAt v (diff w x) = diff (fun i => evaluateAt v (w i)) x := by
  rw [diff,diff,YMCS.Ward.Path.curl,YMCS.Ward.Path.curl,map_sub,map_sub,map_add]

lemma evaluate_incidence (v : Row M) (z : Face M) :
    evaluateAt v (incidence z) = diff v z := by
  rw [incidence,evaluate_diff]
  have a : (fun i => evaluateAt v (Pi.single i 1)) = v := by
    ext i
    simp [evaluateAt,Pi.single_apply,ite_mul]
  rw [a]

lemma evaluate_rising (v : Row M) (u : Axis) (z : Face M) :
    evaluateAt v (rising u z) = increment v u z := by
  rw [rising,map_sub,evaluate_incidence,evaluate_incidence]
  rfl

theorem change_rule (e : DifferenceExtension B μ D) (v : Row M) (u : Axis)
    (x : Face (fine l M)) :
    ∃ a : Face M → ℝ, carries μ l (feet x) feet a ≤ D / (l.val:ℝ)^3 ∧
      increment (liftAt B v) u x = ∑ z, a z * increment v u z := by
  obtain ⟨a,t,w⟩ := e u x
  have y := congrArg (evaluateAt v) t
  simp only [measured,map_sub,evaluate_diff,map_sum,map_smul,smul_eq_mul,evaluate_rising] at y
  exact ⟨a,w,y⟩

theorem face_rule (e : FaceForm p B G) (v : Row M) (x : Face (fine l M)) :
    ∃ (z : Face M) (w : Change M → ℝ),
      feet z = parent l M (feet x) ∧ rent p (feet z) rootAt w ≤ G ∧
      (l.val:ℝ)^2 * diff (liftAt B v) x = diff v z + ∑ y, w y * increment v y.1 y.2 := by
  rcases x with ⟨⟨⟨x,i⟩,c⟩,j⟩
  obtain ⟨w,h,q⟩ := e x i j c
  have a : incidence (((parent l M x,i),c),j) + ∑ y, w y • rising y.1 y.2 =
      (l.val:ℝ)^2 • diff (unrotated B) (((x,i),c),j) := by
    ext i
    simpa only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using q i
  have t := congrArg (evaluateAt v) a
  simp only [map_add,evaluate_incidence,map_sum,map_smul,smul_eq_mul,evaluate_rising,
    evaluate_diff] at t
  exact ⟨(((parent l M x,i),c),j),w,rfl,h,t.symm⟩

#print axioms evaluate_diff
#print axioms evaluate_incidence
#print axioms evaluate_rising
#print axioms change_rule
#print axioms face_rule

end YMCS.Pure
