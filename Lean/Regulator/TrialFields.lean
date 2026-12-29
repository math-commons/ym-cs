import UniformControl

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

def Box {J : Type} (v : J → ℝ) := ∀ i, |v i| ≤ 1

def argument := Sum.elim x ((1/2:ℝ) • u)

def atField (ρ : ℝ) (v : AngleSlot M → ℝ) := ρ • assemble M v

def highField (η ρ : ℝ) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) :=
  response B (atField ρ u) + (η*ρ) • vector x

def view (ρ η : ℝ) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) :=
  (atField ρ u, highField B η ρ u x)

def normalized (ρ : ℝ) (f : Field M → ℝ) (u : AngleSlot M → ℝ) :=
  (ρ^2)⁻¹ * f (lift (atField ρ u))

def Describes (ρ β : ℝ) (A : Field M → ℝ) (G : Dens M) :=
  ∀ᶠ u in 𝓝 (0:AngleSlot M → ℝ),
    SeriesGradient.total G u = (normalized ρ (normalizedAction β A) u : ℂ)

def lowAt := (∑ i, evaluateReal (P.low i) u) +
  (∑ i, evaluateReal (fromDegree 2 (P.quad i)) x) +
  SeriesGradient.total P.rest (argument u x)

def combinedAt := lowAt P u x + SeriesGradient.total U ((1/4:ℝ) • argument u x)


lemma box_arg (hu : Box u) (hx : Box x) : Box (argument u x) := by
  rintro (i|j)
  · exact hx i
  exact Degrees.inside u hu (x := 1/2) (by norm_num) j

lemma boxes {J : Type} [Fintype J] : ∀ᶠ v in 𝓝 (0:J → ℝ), Box v := by
  refine eventually_all.mpr fun j => ?_
  have t := ((continuous_apply j).tendsto (0:J → ℝ)).abs
  exact t.eventually (ge_mem_nhds (by simp))

lemma small_field (ρ : ℝ) : Tendsto (atField (M := M) ρ) (𝓝 0) (𝓝 0) := by
  unfold atField
  simpa only [map_zero,smul_zero] using ((assemble M).continuous.tendsto 0).const_smul ρ

lemma small_pair (ρ η : ℝ) :
    Tendsto (fun z : (AngleSlot M → ℝ) × (Slot l M → ℝ) => view B ρ η z.1 z.2) (𝓝 0) (𝓝 0) := by
  let c : (Slot l M → ℝ) →L[ℝ] Space2 l M :=
    LinearMap.toContinuousLinearMap {
      toFun := vector
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have f := (small_field (M := M) ρ).comp
    (continuous_fst.tendsto (0:(AngleSlot M → ℝ) × (Slot l M → ℝ)))
  have g := c.continuous.tendsto 0
  have t := (response B).continuous.tendsto 0
  rw [map_zero] at g t
  have a := (t.comp f).add ((g.comp (continuous_snd.tendsto _)).const_smul (η*ρ))
  rw [smul_zero,add_zero] at a
  exact f.prodMk_nhds a

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
