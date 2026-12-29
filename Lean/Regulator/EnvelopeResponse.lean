import EnvelopeSpike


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

open YMCS.AnalyticHistory.Powers
namespace Axial

open Schur.Window
variable (x y : Site M) (i j k : Axis) (a t : ℝ)

include old in
theorem actual (ht : 0 < τ) (v : Space M) :
    Schur.block β τ C (Vacuum.components (vel v) k)
      (Vacuum.components (vel (fill (response B v))) k) =
        Schur.value (β/l.val) (Schur.step l M τ C) (Vacuum.components (vel v) k) := by
  obtain ⟨o,r,h,_⟩ := data old
  have d := (stationary_branch B r o ht h).1.differentiableAt (by simp)
  have b : HasDerivAt (fun t : ℝ => selected B (t • v)) (response B v) 0 := by
    have b₀ : HasFDerivAt (selected B) (response B) ((0:ℝ) • v) := by
      simpa only [zero_smul,response] using d.hasFDerivAt
    exact b₀.comp_hasDerivAt 0 (ray_linear v)
  have a := filled_jet (g := fun t : ℝ => selected B (t • v))
    (by rw [zero_smul,selected_zero]) b

  have z := lift_jet (x := fun t : ℝ => t • v) (zero_smul _ v) (ray_linear v)
  have p : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear v).continuousAt.tendsto
  have e := p.eventually (selected_point B)
  have w : atIdentity (fun t : ℝ => B.center (lift (t • v))) (vel (fill (response B v))) := by
    intro j
    refine ⟨?_,fun a₁ a₂ => ((a j).2 a₁ a₂).congr_of_eventuallyEq ?_⟩
    · simpa only [← e.self_of_nhds] using (a j).1
    filter_upwards [e] with t g using by rw [g]
  exact (B.per_color (tower_properties r).1 ht (tower_properties r).2.2.2 z w k).2

def focus (B : Branch l M β τ A) (k : Axis) (v : AngleSlot M) :=
  Vacuum.components (vel (fill (response B (assemble M (Pi.single v 1))))) k

def predictionAt (B : Branch l M β τ A) (x : Site M) (i k : Axis) : Row M :=
  fun v => ((grid l M).full (focus B k v) x i).re

def actionRow (C : Schur.Cov M) (x : Site M) (i k : Axis) : Row M :=
  fun v => if v.2 = k then (Schur.Window.kernel C (v.1.1-x) i v.1.2).re else 0

lemma test_probe (c : Axis) : Vacuum.components (vel (assemble M (Pi.single ((y,j),c) 1))) k =
      spike y j (Complex.ofReal (if c = k then 1 else 0)) := by
  funext w d
  rw [Vacuum.components,vel,color_algebra]
  change Complex.ofReal ((Pi.single ((y,j),c) 1 : Row M) ((w,d),k)) = _
  by_cases t : c = k <;> by_cases r : w = y <;> simp [Pi.single_apply,spike,t,r,Ne.symm,apply_ite Complex.ofReal]

include old in
lemma read_row (ht : 0 < τ) : predictionAt B x i k =
    Pi.single ((x,i),k) 1 - τ • actionRow (Schur.step l M τ C) x i k := by
  funext v
  obtain ⟨⟨y,j⟩,c⟩ := v
  have z := actual B old k ht (assemble M (Pi.single ((y,j),c) 1))
  rw [test_probe y j k c] at z
  have e := response_identity (u := focus B k ((y,j),c)) x y i j (if c = k then 1 else 0) (tower_properties (data old).2.1).1 ht z
  change ((grid l M).full (focus B k ((y,j),c)) x i).re = _
  refine e.trans ?_
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,actionRow,Pi.single_apply,Prod.mk.injEq,spike]
  by_cases h : c = k
  · subst c
    by_cases t : x = y
    · subst y
      by_cases w : i = j
      · subst j
        simp
      simp [w,Ne.symm w]
    simp [t,Ne.symm t]
  simp [h]
end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
