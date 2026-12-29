import AxialUniform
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

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}

open Conversion YMCS.Ward MeasureTheory YMCS.Vertices
namespace Sequence
variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {A₀ : Frame.Chart} {N : ℕ} {a : ℝ} (ha : 0 < a)
open Smoothing.MatrixData Criterion VacuumDensity Inputs

open Retained


variable {L₀ : ℝ}

lemma face_grow {μ : ℝ} (e : FaceTest l τ μ D) (p : D ≤ L₀) : FaceTest l τ μ L₀ := by
  intro n M β C A s B i
  obtain ⟨f,t,u⟩ := e s B i
  refine ⟨f,t,u.trans ?_⟩
  have o := (YMCS.Ward.Path.ratio_pos l).le
  gcongr

/-- The face constant and the noise are fixed before the dilation. The three
positive rates and the two jet budgets may be chosen after the dilation. -/
theorem three_estimates (ht : 0 < τ) (p : 0 ≤ D) :
    ∃ Z L₀ L : ℝ, 0 ≤ Z ∧ 1 ≤ L₀ ∧
    ∀ l : ℕ+, L < l.val →
      (∃ μ, 0 < μ ∧ FaceTest l τ μ D) →
      Uniform l τ 3 → Uniform l τ 4 →
      (∃ μ, 0 < μ ∧ Smooth l τ μ (Z/l.val)) ∧
        Strict l (Z/l.val) ∧ Powers.Room l L₀ ∧ ClosedDisk l τ L₀ := by
  obtain ⟨γ,Z,a,b,links⟩ := Axial.uniform_links ht p
  obtain ⟨L,d⟩ := Criterion.unbounded Z b
  let L₀ := max 1 (max Z D)
  have j : 1 ≤ L₀ := le_max_left _ _
  refine ⟨Z,L₀,max 1 (max L (L₀^4)),b,j,?_⟩
  rintro l m ⟨μ,q,e⟩ cubic quartic
  obtain ⟨j₁,t⟩ := max_lt_iff.mp m
  obtain ⟨j₂,j₃⟩ := max_lt_iff.mp t
  have hl : 2 ≤ l.val := by
    have : 1 < l.val := by exact_mod_cast j₁
    omega
  have room : Powers.Room l L₀ := ⟨j,j₃⟩
  have strict := d l j₂
  have o := lt_min a q
  have g : FaceTest l τ (min γ μ) D := Criterion.face_cut (min_le_right γ μ) e
  have s : Smooth l τ (min γ μ) (Z/l.val) := links hl o (min_le_left _ _) g
  have k : Z/l.val ≤ L₀ * YMCS.Ward.Path.ratio l := by
    rw [YMCS.Ward.Path.ratio,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((le_max_left Z D).trans (le_max_right _ _)) (by positivity)
  have f : FaceTest l τ (min γ μ) L₀ := face_grow g ((le_max_right Z D).trans (le_max_right 1 _))
  exact ⟨⟨_,o,s⟩,strict,room,four_estimates hl ht o strict room k s f cubic quartic⟩

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
