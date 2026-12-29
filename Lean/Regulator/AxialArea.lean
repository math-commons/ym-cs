import AxialDetour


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
variable (w : TreeQuotient.Word Axis) (a : Axis × Bool)

variable (o : Site (fine l M))
lemma hop_bound :
    dist (scaledSite l x) (scaledSite l (x+hop (l := l) (M := M) a)) ≤ 1/l.val ∧
    dist (scaledSite l x) (scaledSite l (base x a)) ≤ 1/l.val := by
  obtain ⟨j,c⟩ := a
  cases c
  · simpa [hop,base,TreeQuotient.signed,show (0:ℝ) ≤ 1/l.val by positivity] using unit_step x j
  have h := unit_step (x-d _ j) j
  rw [sub_add_cancel,dist_comm] at h
  simp only [hop,base,TreeQuotient.signed,if_true,← sub_eq_add_neg]
  exact ⟨h,h⟩

include hr in
lemma sweep_area (g : Bends A r b₁)
    (d : dist (scaledSite l o) (scaledSite l x) ≤ 6) :
    mass l r o (slab x i j l.val A) ≤ l.val*(Real.exp (r*7)*b₁) := by
  refine line_sum _ _ _ fun n u => ?_
  have e := (dist_triangle _ _ _).trans ((add_le_add d (axis_dist x i n u.le)).trans
    (by norm_num : (6:ℝ)+1 ≤ 7))
  exact (shift hr _ _ _ e).trans (mul_le_mul_of_nonneg_left (g _ _ _) (by positivity))

include hr in
lemma area (g : Bends A r b₁)
    (h : dist (scaledSite l o) (scaledSite l x) + w.length*(1/l.val) ≤ 6) :
    mass l r o (detour x i A w) ≤ w.length * (l.val*(Real.exp (r*7)*b₁)) := by
  induction w generalizing x with
  | nil => simp [detour,TreeQuotient.offset,route,mass]
  | cons a w ih =>
    rw [split_path,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at h
    have z := hop_bound x a
    have q := (dist_triangle (scaledSite l o) _ _).trans (add_le_add le_rfl z.1)
    have p := (dist_triangle (scaledSite l o) _ _).trans (add_le_add le_rfl z.2)
    have e : dist (scaledSite l o) (scaledSite l (base x a)) ≤ 6 := by
      linarith only [p,h,show (0:ℝ) ≤ w.length*(1/l.val) by positivity]
    refine (plus _ _ _).trans (add_le_add (ih _ (by linarith only [q,h])) ?_)
    split
    · exact sweep_area hr _ _ _ A o g e
    simpa [mass] using sweep_area hr _ i a.1 A o g e

include hr in
lemma stapled (g : Bends A r b₁) (v : Seeds l) :
    mass l r x (detour x i A (walks l v)) ≤ 6*l.val*(l.val*(Real.exp (r*7)*b₁)) := by
  have q : ((walks l v).length:ℝ) ≤ 6*l.val := by
    exact_mod_cast (walk_length l v).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have b := bend_nn A g
  refine (area hr x i A _ x g ?_).trans (mul_le_mul_of_nonneg_right q (by positivity))
  rw [dist_self,zero_add]
  exact (mul_le_mul_of_nonneg_right q (by positivity)).trans_eq (by field_simp)

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
