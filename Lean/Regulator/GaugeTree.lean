import GaugeRows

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

def height (l : ℕ+) (M : Shape) (x : Site (fine l M)) := ∑ i, (residue l M x i).val

theorem height_bound (x : Site (fine l M)) : height l M x ≤ 3*l.val := by
  have e := sum_le_sum (s := (univ : Finset Axis))
    (fun i _ => Nat.le_of_lt (residue l M x i).isLt)
  simpa only [sum_const,card_univ,Axis,Fintype.card_fin,smul_eq_mul] using! e

lemma height_step (x : Node l M) : height l M x.val = height l M (prev x) + 1 := by
  simp [height,counts x,sum_add_distrib]

def treePrice (l : ℕ+) (r c : ℝ) := Real.exp (r*3) * (3*l.val * (Real.exp (r*3) * c))

include q hr
lemma at_root (k : Axis) (x : Site (fine l M)) :
    mass l r (start l (parent l M x)) (P₁ x k) ≤ height l M x * (Real.exp (r*3)*c) := by
  apply depth (P := fun y =>
    mass l r (start l (parent l M y)) (P₁ y k) ≤ height l M y * (Real.exp (r*3)*c)) _ _ x
  · intro y e
    have z : P₁ y k = 0 := by simpa only [corner_of_root e] using q.corner (parent l M y) k
    unfold Root at e
    simp [height,e,z,mass]
  intro y ih
  rw [height_step,Nat.cast_add,Nat.cast_one,add_mul,one_mul,on_tree B P₁ S q,← same_cell]
  refine (mass_minus _ _ _ _ _).trans (add_le_add ih ?_)
  exact (shift hr _ _ _ (pin_bound (prev y))).trans
    (mul_le_mul_of_nonneg_left (q.row (Slice.incoming y) k) (Real.exp_pos _).le)

theorem gauge_bound (p : 0 ≤ c) (x : Site (fine l M)) (k : Axis) :
    mass l r x (P₁ x k) ≤ treePrice l r c := by
  have h : (height l M x:ℝ) ≤ 3*l.val := by exact_mod_cast height_bound x
  have f := pin_bound (l := l) (M := M) x
  rw [dist_comm] at f
  refine (shift hr _ _ _ f).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  exact (at_root hr B P₁ S q k x).trans (mul_le_mul_of_nonneg_right h (by positivity))

theorem next_bound (p : 0 ≤ c) (x : Edge l M) (k : Axis) :
    mass l r x.1 (P₁ (step x.1 x.2) k) ≤ Real.exp (r*(1/l.val)) * treePrice l r c :=
  (shift hr _ _ _ (unit_step x.1 x.2)).trans (mul_le_mul_of_nonneg_left
    (gauge_bound hr B P₁ S q p (step x.1 x.2) k) (Real.exp_pos _).le)

end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
