import TowerExact
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

def TallTop (σ T₀ B : ℝ) (N : Shape) :=
  ∃ T, T₀ ≤ T ∧ B ≤ exp (σ*T/2) ∧ SideFloor 1 T N ∧
    Forest.count N*(2*(2*exp (-(σ*T)))) ≤ 1

def ceilingCube (x : ℝ) : Shape :=
  fun _ => ⟨(⌈x⌉₊).factorial,Nat.factorial_pos _⟩

lemma ceiling_covers (h : Forest.count M ≤ x) : Rect M (ceilingCube x) := by
  intro i
  have b : ((M i).val:ℝ) ≤ Forest.count M := by
    rw [Rect.count_map]
    have t : (M i).val ≤ ∏ j, (M j).val :=
      Finset.single_le_prod' (f := fun j => (M j).val) (fun j _ => (M j).pos) (mem_univ i)
    exact_mod_cast t
  exact Nat.dvd_factorial (M i).pos (by exact_mod_cast (b.trans h).trans (Nat.le_ceil x))

lemma ceilings (σ T₀ B x : ℝ) (u : 0 < σ) :
    ∃ N, TallTop σ T₀ B N ∧ ∀ M, Forest.count M ≤ x → Rect M N := by
  let G := ceilingCube x
  have v := ((cover_decay (Forest.count G) u).comp next_height).eventually
    (ge_mem_nhds zero_lt_one)
  obtain ⟨j,⟨a,b⟩,d⟩ := ((eventually_height u T₀ B).and v).exists
  refine ⟨expand G j,⟨_,a,b,side_n G j,?_⟩,
    fun M e => (ceiling_covers e).trans (expands G j)⟩
  rw [expand_units]
  simp only [Function.comp_apply,coverCost] at d
  exact le_trans (le_of_eq (by ring)) d

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
