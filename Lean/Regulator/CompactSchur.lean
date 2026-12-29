import SchurEntry
import RealEntries
import PhysicalMatrix
/-!
The raw high Hessian on the compact branch. Its inverse in the
stationary chart is the previously controlled inverse at zero.
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

def path (u : Vars M) := selected B (assemble M u)

def atStationary := Reduced.graph (assemble M) (path B)

def direction (e : AngleSlot M) := assemble M (unit e)

def susceptibility (u : Vars M) :=
  green (energy l M β τ A) (atStationary B u)

def highOp (u : Vars M) :=
  Reduced.high (energy l M β τ A) (atStationary B u)

def mixedColumn (e : AngleSlot M) (u : Vars M) :=
  cross (energy l M β τ A) (atStationary B u) (direction e)

def immediate (e c : AngleSlot M) (u : Vars M) :=
  low (energy l M β τ A) (atStationary B u) (direction e) (direction c)

lemma station_zero : atStationary B 0 = 0 := by
  simp [atStationary,Reduced.graph,path,selected_zero]

lemma station_tends : Tendsto (atStationary B) (𝓝 0) (𝓝 0) := by
  have a : Tendsto (assemble M) (𝓝 0) (𝓝 0) := by simpa using (assemble M).continuous.tendsto 0
  exact a.prodMk_nhds ((selected_limit B).comp a)

variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
    (H : Form (bare l M τ (normalizedAction β A) 1 1))

include old

lemma station_equation :
    ∀ᶠ u in 𝓝 0, score (energy l M β τ A) (atStationary B u) = 0 := by
  have a : Tendsto (assemble M) (𝓝 0) (𝓝 0) := by simpa using (assemble M).continuous.tendsto 0
  exact a.eventually (zero_score B old)

lemma high_zero (x : Space2 l M) : highOp B 0 x = H.op x := by
  rw [highOp,station_zero,high_eq (regular_energy old),chart_hessian B old H]

include ht in
lemma nonsingular_zero : IsUnit (highOp B 0) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  obtain ⟨_,_,_,_,a⟩ := common_inverse l ht
  obtain ⟨W,b⟩ := a old B
  have k : Function.LeftInverse (inverse W) (highOp B 0) := fun x => by
    rw [high_zero B old W,left]
  exact ⟨k.injective,LinearMap.injective_iff_surjective.mp k.injective⟩

include ht in
lemma green_zero (x : Space2 l M) : susceptibility B 0 x = inverse H x := by
  apply solve_of_unit (nonsingular_zero B old ht)
  change highOp B 0 (inverse H x) = x
  rw [high_zero B old H,Moving.right H]

include ht in
lemma nearby :
    ∀ᶠ u in 𝓝 0, IsUnit (highOp B u) ∧
      (highOp B u).toLinearMap = Moving.physical B 1 u := by
  have b := nonsingular_zero B old ht
  rw [highOp,station_zero] at b
  have s := regular_energy old
  filter_upwards [(station_tends B).eventually (invertible_near s b),
    (station_tends B).eventually (s.eventually (by simp))] with u inv a
  refine ⟨inv,?_⟩
  have eq : Moving.center B 1 u = atStationary B u := by
    simp [Moving.center,atField,atStationary,Reduced.graph,path]
  rw [Moving.physical,eq]
  exact LinearMap.ext (high_eq a)

include ht in
lemma regular_path : ContDiffAt ℝ ω (path B) 0 := by
  obtain ⟨o,r,h,_⟩ := data old
  apply ContDiffAt.comp _ _ (assemble M).contDiff.contDiffAt
  rw [map_zero]
  exact (stationary_branch B r o ht h).1

omit old in
lemma value_eq :
    value (β/l.val) B.output =ᶠ[𝓝 0] energy l M β τ A ∘ atStationary B := by
  have a : Tendsto (assemble M) (𝓝 0) (𝓝 0) := by simpa using (assemble M).continuous.tendsto 0
  filter_upwards [a.eventually (selected_value B)] with u eq
  simp only [value,Function.comp_apply,energy,atStationary,Reduced.graph,path,eq]
  rw [div_eq_mul_inv,div_eq_mul_inv, mul_inv_rev,inv_inv]
  ring

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
