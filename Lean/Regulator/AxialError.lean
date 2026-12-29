import AxialMass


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

variable (x : Site (fine l M)) (i j : Axis) (n : ℕ)
variable (A S : Links (fine l M) (Row M)) (p : Site (fine l M) → Row M)
variable {b₁ : ℝ} {U : Finset Axis}

def Bends (A : Links (fine l M) (Row M)) (r b₁ : ℝ) :=
  ∀ x i j, mass l r x (curl A x i j) ≤ b₁

def extra (l : ℕ+) (r b₁ : ℝ) := 2*l.val*(Real.exp (r*2)*b₁)

lemma bend_nn (g : Bends A r b₁) : 0 ≤ b₁ :=
  (mass_pos _ _ _ _).trans (g 0 0 0)

include hr in
lemma slab_bound (g : Bends A r b₁) (e : n ≤ l.val) :
    mass l r x (slab (floorAt l x i) i j n A) ≤ l.val*(Real.exp (r*2)*b₁) := by
  have u := bend_nn A g
  refine (line_sum x n _ (fun k w => moved hr x i _ (w.le.trans e) (g _ _ _))).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) (by positivity)

def err (i : Axis) (A : Links (fine l M) (Row M)) : Links (fine l M) (Row M) :=
  turn A (gaugeAt i A) - interp i A

include hr in
lemma error_bound (g : Bends A r b₁) :
    mass l r x (err i A x j) ≤ extra l r b₁ := by
  have u := bend_nn A g
  simp only [err,Pi.sub_apply]
  by_cases e : j = i
  · subst j
    rw [normal]
    simp only [interp,if_true,sub_self]
    simp only [mass,Pi.zero_apply,abs_zero,mul_zero,sum_const_zero,extra]
    positivity
  rw [beside _ _ _ _ (Ne.symm e),add_sub_cancel_left]
  obtain ⟨a,b⟩ := frac_bounds x i
  refine (mass_minus _ _ _ _ _).trans ?_
  rw [times _ _ a]
  have v := slab_bound hr x i j _ A g (show pos l x i ≤ l.val from (residue l M x i).isLt.le)
  exact (add_le_add v ((mul_le_of_le_one_left (mass_pos _ _ _ _) b).trans
    (slab_bound hr x i j _ A g le_rfl))).trans_eq (by unfold extra; ring)

include hr in
lemma avg_error (g : Bends A r b₁) :
    mass l r x (avg x j (err i A)) ≤ Real.exp (r*1)*extra l r b₁ := by
  rw [avg,times _ _ (by positivity)]
  have h (k : ℕ) (w : k < l.val) : mass l r x (err i A (go x j k) j) ≤
      Real.exp (r*1)*extra l r b₁ :=
    (shift hr _ _ _ (axis_dist x j k w.le)).trans
      (mul_le_mul_of_nonneg_left (error_bound hr _ _ _ A g) (by positivity))
  exact (mul_le_mul_of_nonneg_left (line_sum x l.val _ h) (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (by positivity) _)

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
