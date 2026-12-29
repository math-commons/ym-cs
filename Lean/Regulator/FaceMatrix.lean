import UnrotatedCurl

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


def Extension (B : Branch l M β τ A) (r D : ℝ) :=
  ∀ i : Face (fine l M), ∃ a : Face M → ℝ,
    diff (unrotated B) i = ∑ j, a j • incidence j ∧
    carries r l (feet i) feet a ≤ D * YMCS.Ward.Path.ratio l * YMCS.Ward.Path.ratio l

lemma carry_rate {ι : Type} [Fintype ι] (x : Site (fine l M)) (y : ι → Site M) (f : ι → ℝ)
    (a : α ≤ r) : carries α l x y f ≤ carries r l x y f :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right a dist_nonneg)) (abs_nonneg _)

include q in
lemma one_step (η : ℝ) (T : AnalyticHistory.Map (fine l M) M) (a : α ≤ r)
    (d : T.dest = parent l M) (e : T.rows = reference (smoothed S η))
    (b : c ≤ D * YMCS.Ward.Path.ratio l) (g : Extension B r D) :
    Single l α D T := by
  refine ⟨d,fun i => ⟨S i.1 i.2,?_,?_⟩,?_⟩
  · rw [e,matrix_reference]
  · refine (carry_rate _ _ _ a).trans ?_
    rw [priced_row]
    exact (q.row i.1 i.2).trans b
  intro i
  obtain ⟨f,j,k⟩ := g i
  refine ⟨f,?_,(carry_rate _ _ _ a).trans k⟩
  rw [face_image S η T e,unrotated_face B P₁ S q,j,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,basic_image]

def FaceTest (l : ℕ+) (τ r D : ℝ) :=
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Inputs.Stage l τ n (fine l M) β C A → ∀ B : Branch l M β τ A, Extension B r D
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
