import SmoothingDisk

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

abbrev Row (M : Shape) := AngleSlot M → ℝ
abbrev Potential (l : ℕ+) (M : Shape) := Site (fine l M) → Axis → Row M
abbrev EdgeRows (l : ℕ+) (M : Shape) := Edge l M → Axis → Row M

def pairing (v u : Row M) := ∑ j, v j * u j
def gauge (P : Potential l M) : Gauge l M := fun u y k => pairing (P y k) u

def mass (l : ℕ+) (r : ℝ) (y : Site (fine l M)) (v : Row M) :=
  ∑ j, Real.exp (r * dist (scaledSite l y) (rawMark l M j)) * |v j|

structure Representative (B : Branch l M β τ A) (P : Potential l M) (S : EdgeRows l M)
    (r c : ℝ) : Prop where
  corner : ∀ y k, P (start l y) k = 0
  row : ∀ i k, mass l r i.1 (S i k) ≤ c
  identity : ∀ i k u, pairing (S i k) u = pairing (P i.1 k) u +
    fill (response B (assemble M u)) i k - pairing (P (step i.1 i.2) k) u

lemma mass_pos (l : ℕ+) (r : ℝ) (x : Site (fine l M)) (v : Row M) : 0 ≤ mass l r x v :=
  sum_nonneg fun _ _ => by positivity

lemma mass_minus (l : ℕ+) (r : ℝ) (x : Site (fine l M)) (v a : Row M) :
    mass l r x (v-a) ≤ mass l r x v + mass l r x a := by
  rw [mass,mass,mass,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)

include hr in
lemma shift (x y : Site (fine l M)) (v : Row M) {d : ℝ}
    (p : dist (scaledSite l x) (scaledSite l y) ≤ d) :
    mass l r x v ≤ Real.exp (r*d) * mass l r y v := by
  rw [mass,mass,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc,← Real.exp_add,← mul_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((dist_triangle _ _ _).trans (add_le_add_left p _)) hr)) (abs_nonneg _)

variable (P₁ : Potential l M) (S : EdgeRows l M)
    (q : Representative B P₁ S r c)
include q in
lemma on_tree (y : Node l M) (k : Axis) :
    P₁ y.val k = P₁ (prev y) k - S (Slice.incoming y) k := by
  funext j
  have m : marked l M (Slice.incoming y) := ⟨y,rfl⟩
  have g := q.identity (Slice.incoming y) k (Pi.single j 1)
  have z : step (Slice.incoming y).1 (Slice.incoming y).2 = y.val := arrive y
  rw [fill,dif_pos m,z] at g
  simp [pairing,Pi.single_apply] at g
  change P₁ y.val k j = P₁ (Slice.incoming y).1 k j - S (Slice.incoming y) k j
  linarith

end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
