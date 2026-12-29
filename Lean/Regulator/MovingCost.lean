import ConstantRows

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

variable {p₀ q₀ : ℝ}

variable (S : SeriesMat l M)

def movingForm := (1+adjust Y)ᵀ * (unitMat W.op * (1-S)) * (1+adjust Y)
def change := movingForm W Y S - unitMat W.op
def perturb (D p q : ℝ) := D*(2*width p+(width p)^2+(1+width p)^2*q)

lemma decompose {I V : Type} [Fintype I] [DecidableEq I] [Ring V] (B H X : Matrix I I V) :
    (1+B)ᵀ * (H * (1-X)) * (1+B) - H =
      Bᵀ * H + H * B + Bᵀ * H * B + ((1+Bᵀ)*(H*(-X))*(1+B)) := by
  rw [Matrix.transpose_add,Matrix.transpose_one]
  noncomm_ring

lemma width_nn (p : 0 ≤ p₀) : 0 ≤ width p₀ := by unfold width; positivity

theorem cost_bound (d : 0 ≤ D) (p : 0 ≤ p₀) (q : 0 ≤ q₀)
    (a : KernelRows.Rows (geo l M hr) (unitMat W.op) D)
    (b : Rows loc (rawMark l M) hr p₀ Y)
    (c : KernelRows.Rows (geo l M hr) S q₀) :
    KernelRows.Rows (geo l M hr) (change W Y S) (perturb D p₀ q₀) := by
  have e := width_nn p
  have w := add_nonneg zero_le_one e
  obtain ⟨u,v⟩ := adjust_price hr Y b
  have y : KernelRows.Rows (geo l M hr) (-S) q₀ := by
    simpa using KernelRows.scale c (-1:ℝ)
  have z := KernelRows.one (geo l M hr)
  have h₁ := KernelRows.product v a d
  have h₂ := KernelRows.product (KernelRows.pair z v)
    (KernelRows.product a y q) (mul_nonneg d q)
  rw [change,movingForm,decompose]
  exact KernelRows.mono (KernelRows.pair
    (KernelRows.pair (KernelRows.pair h₁ (KernelRows.product a u e)) (KernelRows.product h₁ u e))
    (KernelRows.product h₂ (KernelRows.pair z u) w)) (le_of_eq (by unfold perturb; ring))

lemma read_moving (v : Value (AngleSlot M →₀ ℕ)) {y : Space2 l M}
    (t : ∀ j : Slot l M, evaluate v (Y j) = (y j.1 j.2 : ℂ)) :
    Jacobian.read v (movingForm W Y S) =
      (mat (frame y))ᵀ * (mat W.op * (1 - Jacobian.read v S)) * mat (frame y) := by
  let f : SeriesMat l M →ₐ[ℝ] Matrix (Slot l M) (Slot l M) ℂ := (evaluate v).mapMatrix
  change f ((1+adjust Y)ᵀ * (unitMat W.op * (1-S)) * (1+adjust Y)) = _
  have j : f ((1+adjust Y)ᵀ) = (f (1+adjust Y))ᵀ := rfl
  have e : f 1 = 1 := f.map_one
  rw [map_mul,map_mul,j,map_mul,map_sub,map_add,e]
  rw [show f (unitMat W.op) = _ from read_unit W.op v,
    show 1 + f (adjust Y) = _ from adjust_eval Y v t]
  rfl

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
