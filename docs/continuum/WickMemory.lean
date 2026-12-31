import WickHistory
import WickRescale
/-!
# The old triple and the two old cross terms, including both centerings
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical Matrix
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
open YMCS.Curvature.Block.Matching Cluster
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.CloverTail
open YMCS.CloverTail.Wick (finished)
open YMCS.CloverTail.Gaussian (tri tree trilinear)
open YMCS.AnalyticHistory.Powers (Face)

variable {l : ℕ+} {τ : ℝ} {g L : ℝ}
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b n k : ℕ}

open YMCS.Curvature.Block
open PairStep PairStep.Inherited Transport
open ProbabilityTheory
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path) (ht : 0 < τ) (q : t.Readings)


section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g h p r : E → ℝ} (μ : Average E)

theorem peel (x : Poly f) (y : Poly g) :
    μ.eval (fun z => (f z - μ.eval f) * g z) = μ.cov f g := by
  simp only [Average.cov,sub_mul,μ.sub (x.mul y) ((Poly.const _).mul y),μ.scale]

theorem old_eval (a : Poly h) (b : Poly f) (c : Poly g) (e : Poly p) (d : Poly r) :
    μ.eval (fun z => h z + ((f z - μ.eval f) * r z + (g z - μ.eval g) * p z)) =
      μ.eval h + (μ.cov f r + μ.cov g p) := by
  rw [← peel μ b d,← peel μ c e,← μ.add ((b.sub (.const _)).mul d)
    ((c.sub (.const _)).mul e),← μ.add a (((b.sub (.const _)).mul d).add
    ((c.sub (.const _)).mul e))]

end

variable (i j : Fin (A.h.n+1)) (e : i ≤ j)
local notation "α₀" => A.markScale t

def inheritedTriple (z : (t.edge j).first.Tangent) :=
  let h := (A.gaussState t ht q i).HXY
  (A.markScale t)^2 * (h (t.back i j e z) - h 0)

lemma inherited_zero : A.inheritedTriple t ht q i j e 0 = 0 := by
  simp [inheritedTriple]

theorem split_old :
    let μ := (t.kernel ht q j).law 0
    let s := (A.gaussState t ht q j).normalized (A.markScale t)
    let p := A.priorGaussian t ht q i j e
    (∫ Z, A.gaussianOld t ht q i j e Z ∂t.standard j) =
      μ.eval (A.inheritedTriple t ht q i j e) + (μ.cov s.X (p 1) + μ.cov s.Y (p 0)) := by
  intro μ s p
  have h : Poly (A.inheritedTriple t ht q i j e) := (Poly.const _).mul
    (((A.gaussState t ht q i).hxy.pull (t.back i j e)).sub (.const _))
  have r (a : Fin 2) : Poly (p a) := (A.prior_quad t ht q i j a e).1
  have z (f) : μ.eval f =
      ∫ Y, f ((t.edge j).high (t.pairCores q j) Y) ∂t.standard j :=
    (t.edge j).eval_origin (t.pairCores q j) ht f
  rw [← old_eval μ h s.x s.y (r 0) (r 1),z,z s.X,z s.Y]
  rfl

variable {K X Y : A.CurlMat t} (d : A.InitialForms t K X Y)
include d

theorem prior_forms :
    Moments.Form (A.coord t j) (α₀ • Gaussian.pair K X (A.past t ht q i.val))
      (A.priorGaussian t ht q i j e 0) ∧
    Moments.Form (A.coord t j) (α₀ • Gaussian.pair K Y (A.past t ht q i.val))
      (A.priorGaussian t ht q i j e 1) := by
  have a := A.at_input t ht q d i
  exact ⟨(a.pairHX.recenter.scale _).pull (t.back i j e) (map_zero _) (A.coord_back t j i e),
         (a.pairHY.recenter.scale _).pull (t.back i j e) (map_zero _) (A.coord_back t j i e)⟩

theorem old_integral :
    (∫ Y, A.gaussianOld t ht q i j e Y ∂t.standard j) =
      α₀^2 * oldMoment K X Y (A.past t ht q i.val) (A.piece t ht q j.val) := by
  have a := A.at_input t ht q d i
  have c := A.at_input t ht q d j
  have b : Moments.Form (A.coord t j) (α₀^2 • Gaussian.tree K X Y (A.past t ht q i.val))
      (A.inheritedTriple t ht q i j e) :=
    (a.triple.recenter.scale _).pull (t.back i j e) (map_zero _) (A.coord_back t j i e)
  obtain ⟨p,r⟩ := A.prior_forms t ht q i j e d
  have f := A.high_step t ht q j
  have m := f.law 0
  rw [f.origin] at m
  refine (A.split_old t ht q i j e).trans ?_
  have x := m.cov (c.left.recenter.scale α₀) r
  have y := m.cov (c.right.recenter.scale α₀) p
  refine (congrArg₂ (· + ·) (m.mean b) (congrArg₂ (· + ·) x y)).trans ?_
  simp only [inherited_zero,Moments.quad_zero,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,oldMoment]
  ring

theorem memory_integral (n : ℕ) :
    A.memoryValue t ht q j n =
      A.physicalScale t * oldMoment K X Y (A.past t ht q (j.val-n)) (A.piece t ht q j.val) := by
  rw [memoryValue,A.old_integral t ht q _ _ _ d,mul_div_right_comm]
  rfl

#print axioms split_old
#print axioms prior_forms
#print axioms old_integral
#print axioms memory_integral

end Aligned
end YMCS.Torus.ParityClover.Grid
end
