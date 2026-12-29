import HomeShell

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)


open Metric

def radiusSet (i : RootIndex l M) (n : Slot l M →₀ ℕ) :=
  {locate (home l M i)} ∪ markAt l M '' (n.support : Set (Slot l M))

def width (n : Slot l M →₀ ℕ) :=
  diam (anchor l M '' (supportAt n : Set (Free l M)))

def rateOut (s : Scale l m H) := (s.r/2) * l.val

lemma rate_pos : 0 < rateOut s := by
  have p := s.disk.data.pos
  unfold rateOut
  positivity

variable (i : RootIndex l M) (n : Slot l M →₀ ℕ)

lemma present {x : Free l M} (h : x ∈ supportAt n) : locate x.val.1 ∈ radiusSet i n := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact Or.inr ⟨j,hj,rfl⟩

lemma width_bound :
    width n ≤ (1/l.val) * diam (radiusSet i n) := by
  apply diam_le_of_forall_dist_le (mul_nonneg (by positivity) diam_nonneg)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [anchor,anchor,scaledSite,scaledSite,YMCS.Ward.Path.scaled (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (dist_le_diam_of_mem (Set.toFinite _).isBounded (present i n hx) (present i n hy))
    (by positivity)

def falloff (s : Scale l m H) (x : Free l M) (i : RootIndex l M) :=
  Real.exp (-(s.r/2) * dist (locate x.val.1) (locate (home l M i)))

def rawWeight (s : Scale l m H) (i : RootIndex l M) :=
  w (markAt l M) s.disk.data.pos.le {locate (home l M i)}

theorem split_weight {x : Free l M} (hx : x ∈ supportAt n) :
    Real.exp (rateOut s * width n) ≤ falloff s x i * (rawWeight s i).val n := by
  have p := half_pos s.disk.data.pos
  have a := mul_le_mul_of_nonneg_left (width_bound i n) (rate_pos s).le
  have h : rateOut s * (1/l.val * diam (radiusSet i n)) = s.r/2 * diam (radiusSet i n) := by
    unfold rateOut
    field_simp
  have e := dist_le_diam_of_mem (Set.toFinite _).isBounded (present i n hx)
    (show locate (home l M i) ∈ radiusSet i n from Or.inl rfl)
  change _ ≤ Real.exp _ * Real.exp (s.r * diam (radiusSet i n))
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [a.trans_eq h,mul_le_mul_of_nonneg_left e p.le]


end
end YMCS.Torus.Vacuum.Slice
