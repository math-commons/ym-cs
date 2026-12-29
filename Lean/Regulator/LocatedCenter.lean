import PhysicalStationarity
import RealDomain
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

variable {F : Entries l M → Series (Letter l M)} {p : Space M × Space2 l M}
  (R : MixedRecipe b y) (hb : 0 < β) (a : Models F b β τ A)
  (h : ‖encode l M y (p,0)‖ < 1)

def basePoint (E : Branch l M β τ A) (V : Field M) :=
  (Vacuum.coord V,rawCoord l M (E.center V))

variable {E : Branch l M β τ A} {V : Field M} (pq : 0 < q)
  (c : LocalChoice B E q d hr σ (b/4) t X) (s : Small q V)

include c s
lemma center_read :
    rawPoint (rawCoord l M (E.center V)) = E.center V := by
  rw [c.center V s,choose,raw_coords]

lemma same_slice :
    (fun z => Slice.physical E (Vacuum.coord V,z)) =
      (fun z => triple β τ A (basePoint E V,z)) := by
  have m := (c.pair.inside _ s).2.2.1
  funext z
  simp only [Slice.physical,m,triple,mixedEnergy,basePoint,center_read c s]

open scoped Matrix.Norms.L2Operator in
include pq R hb a in
theorem located (e : ‖encode l M y (basePoint E V,0)‖ < 1) :
    Comparison.Location E V := by
  obtain ⟨_,_,idV,cc,ct,reg,_,z⟩ := c.pair.inside V s
  have h₁ := regular_triple R hb a e
  have h₂ := physical_zero hb (regular_raw R hb a e) z
  refine ⟨ct,cc,idV,?_,?_⟩
  · let F (z : Space M × Space2 l M) := ((z.1,selected E z.1),z.2)
    have f : ContDiffAt ℝ ω F (Vacuum.coord V,0) :=
      (contDiffAt_fst.prodMk (reg.comp (f := Prod.fst) (Vacuum.coord V,(0:Space2 l M)) contDiffAt_fst)).prodMk contDiffAt_snd
    have x : F (Vacuum.coord V,0) = (basePoint E V,0) := by
      simp only [F,selected,basePoint,idV]
    rw [← x] at h₁
    refine (h₁.comp _ f).congr_of_eventuallyEq ?_
    have j := cont_lift.tendsto (Vacuum.coord V)
    rw [idV] at j
    have event : ∀ᶠ W in 𝓝 V, Small q W := by
      simp only [small_iff pq] at s ⊢
      exact Metric.isOpen_ball.mem_nhds s
    filter_upwards [(j.comp (continuous_fst.tendsto (Vacuum.coord V,(0:Space2 l M)))).eventually
      event] with z v
    simp only [Slice.physical,Function.comp_apply,triple,mixedEnergy,F,selected,
      center_read c (show Small q (lift z.1) from v)]
  · change fderiv ℝ (fun z => Slice.physical E (Vacuum.coord V,z)) 0 = _
    rw [same_slice c s]
    exact h₂

theorem physical_block (u : Comparison.Location E V)
    (g : ContDiffAt ℝ ω (triple β τ A) (basePoint E V,0)) :
    Stationary.block (Slice.physical E) (Vacuum.coord V,0) =
      Stationary.block (triple β τ A) (basePoint E V,0) := by
  rw [← Stationary.vertical u.2.2.2.1,← Stationary.vertical g]
  simp only [same_slice c s]

end
end YMCS.Torus.Vacuum.Slice.Continuation
