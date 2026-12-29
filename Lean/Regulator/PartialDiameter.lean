import PartialTimes
/-! A single weighted series estimate at radius 2^p r controls the
diameter of all marked positions and the link being differentiated. -/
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

open YMCS.Variation Assembly.Smoothing.MatrixData
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
open Continuation
open Real
variable {J Y : Type} [Fintype J] (T : Series J)
variable [PseudoMetricSpace Y] [Finite Y] (q : J → Y) (x : Y) {r : ℝ} (hr : 0 ≤ r)

def scene (q : J → Y) (x : Y) (v : Fin p → J) : Set Y :=
  insert x (Set.range fun i => q (v i))

omit [Fintype J] in
lemma scene_step (v : Fin (p+1) → J) :
    diam (scene q x v) ≤
      dist (q (v (Fin.last p))) x + diam (scene q (q (v (Fin.last p))) (Fin.init v)) := by
  let y := q (v (Fin.last p))
  let U := scene q y (Fin.init v)
  have a : scene q x v ⊆ ({y,x} : Set Y) ∪ U := by
    rintro z (h|⟨i,rfl⟩)
    · exact Or.inl (Or.inr h)
    induction i using Fin.lastCases with
    | last => exact Or.inl (Or.inl rfl)
    | cast i => exact Or.inr (Or.inr ⟨i,rfl⟩)
  exact (diam_mono a (Set.toFinite _).isBounded).trans
    ((diam_union' ⟨y,Or.inl rfl,Or.inl rfl⟩).trans_eq (by rw [diam_pair]))

def rate (r : ℝ) : ℕ → ℝ
  | 0 => r
  | n+1 => rate r n + rate r n

def bill : ℕ → ℝ
  | 0 => 1
  | n+1 => 4^n * bill n

lemma base_le (p : ℕ) (h : 0 ≤ r) : r ≤ rate r p := by
  induction p with
  | zero => exact le_rfl
  | succ n u => rw [rate]; linarith

lemma bill_pos (p : ℕ) : 0 < bill p := by
  induction p with
  | zero => exact zero_lt_one
  | succ n u => rw [bill]; positivity

theorem marked_decay (v : Fin p → J) :
    ‖markedAt T v‖ ≤ bill p *
      SpatialCost.cost (w q (hr.trans (base_le p hr)) {x}) T *
        exp (-r * diam (scene q x v)) := by
  induction p generalizing T x with
  | zero =>
    have e : scene q x v = {x} := by simp [scene]
    rw [e,diam_singleton,mul_zero,exp_zero,mul_one,bill,one_mul]
    exact (marked_zero T v).trans (boundNorm _ _)
  | succ n u =>
    let y := q (v (Fin.last n))
    let G := partialRow T (v (Fin.last n))
    let R := rate r n
    have h := hr.trans (base_le n hr)
    have a := u G y (Fin.init v)
    have b := (partial_bound T (v (Fin.last n)) q h x).2
    rw [marked_next,norm_smul,norm_pow,Real.norm_eq_abs,abs_of_pos (by norm_num : (4:ℝ) > 0),bill]
    have k := (bill_pos n).le
    refine (mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 4^n)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left b k) (exp_pos _).le) (by positivity : (0:ℝ) ≤ 4^n)).trans ?_
    let C := SpatialCost.cost (w q (add_nonneg h h) {x}) T
    let d := diam (scene q y (Fin.init v))
    have z : 0 ≤ C := SpatialCost.nonneg _ _
    have t : -R * dist y x + -r * d ≤ -r * diam (scene q x v) := by
      apply le_trans _ (mul_le_mul_of_nonpos_left (scene_step q x v) (neg_nonpos.mpr hr))
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (neg_le_neg (base_le _ hr)) dist_nonneg) le_rfl
    change 4^n * (bill n * (exp (-R * dist y x) * C) * exp (-r*d)) ≤
      4^n * bill n * C * exp _
    apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr t) (by positivity))
    rw [exp_add]
    exact le_of_eq (by ring)

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
