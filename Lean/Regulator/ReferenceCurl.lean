import GaugeReference

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)


namespace Smoothing

namespace MatrixData

variable (P₁ : Potential l M) (S : EdgeRows l M)
    (q : Representative B P₁ S r c)

open Conversion

open YMCS.AnalyticHistory.Powers
variable {N : Shape}

def asSeries (M : Shape) : Row M →ₗ[ℝ] OutputSeries M where
  toFun z := ∑ j, z j • variableRow j
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,smul_sum,smul_eq_mul,smul_smul,RingHom.id_apply]

def diff {Z : Type} [AddCommGroup Z] (v : AngleSlot N → Z) (f : Face N) :=
  YMCS.Ward.Path.curl (fun x i => v ((x,i),YMCS.AnalyticHistory.color f.1))
    (feet f) (YMCS.AnalyticHistory.axis f.1) f.2

def incidence (f : Face N) : Row N := diff (fun i => Pi.single i (1:ℝ)) f

def stencil (S : EdgeRows l M) (f : Face (fine l M)) : Row M :=
  diff (fun i => S i.1 i.2) f

lemma linear_image (v : AngleSlot N → Row M) (f : Face N) :
    asSeries M (diff v f) = diff (fun i => asSeries M (v i)) f := by
  rw [diff,diff,YMCS.Ward.Path.curl,YMCS.Ward.Path.curl,map_sub,map_sub,map_add]

lemma symbol (i : AngleSlot M) :
    asSeries M (Pi.single i (1:ℝ)) = variableRow i := by
  simp [asSeries,Pi.single_apply,ite_smul]

lemma basic_image (i : Face M) :
    asSeries M (incidence i) = faces (basic M) i := by
  rw [incidence,linear_image]
  simp only [symbol]
  rfl

lemma face_image (η : ℝ) (T : AnalyticHistory.Map (fine l M) M)
    (e : T.rows = reference (smoothed S η)) (i : Face (fine l M)) :
    faces T i = asSeries M (stencil S i) := by
  rw [stencil,linear_image]
  change diff T.rows i = _
  rw [e]
  exact congrArg (fun t => diff t i) (funext (matrix_reference S η))
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
