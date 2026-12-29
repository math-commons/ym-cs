import RestoreFactor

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

variable {m H : ℝ} (s : Scale l m H) {U : Field (fine l M)} {V : Field M}
    {τ : ℝ} (W : Form (bare l M τ energy V U))

variable {z : ℝ} (u : Slot l M → ℝ) (h : ∀ j, |u j| ≤ 1)


abbrev RootIndex (l : ℕ+) (M : Shape) :=
  Origin l M ⊕ Site (fine l M) ⊕ Free l M

def home (l : ℕ+) (M : Shape) : RootIndex l M → Site (fine l M) :=
  Sum.elim (whereAt l M) (Sum.elim id (fun i => i.val.1))

def surplus : RootIndex l M → ℕ := Sum.elim (fun _ => 2) (fun _ => 0)

def dataPrice (s : Scale l m H) (τ : ℝ) (k : ℤ) (z : ℝ) :=
  max (classPrice s τ) (max (sourceBound s k * z) (priceJac s z))

def build (s : Scale l m H) (W : Form (bare l M τ energy V U)) (z : ℝ)
    (L : Origin l M → HighSeries l M) (D : Site (fine l M) → HighSeries l M) :
    RootIndex l M → HighSeries l M :=
  Sum.elim (fun i => (-1:ℝ) • fromDegree 3 (L i))
    (Sum.elim (fun x => fromDegree 1 (D x)) (fun i => fromDegree 1 (jacSeries W s z i)))

structure Anchored (s : Scale l m H) (C : ℝ) (G : RootIndex l M → HighSeries l M) : Prop where
  price : ∀ i, BoundAt s (home l M i) (G i) C
  starts : ∀ i n, deg n ≤ surplus i → entry n (G i) = 0

theorem build_bound {L : Origin l M → HighSeries l M} (a : Expansion s W τ z V U L)
    {k : ℤ} {D : Site (fine l M) → HighSeries l M} (b : Relative W s U k z D)
    (c : Controls m H W) (p : 0 ≤ z) (h : z ≤ allowed s) :
    Anchored s (dataPrice s τ k z) (build s W z L D) := by
  constructor
  · rintro (i|x|j)
    · simp only [BoundAt,home,build,Sum.elim_inl,scaleCost,abs_neg,abs_one,one_mul]
      exact ((select_bound _ _ _).trans (a.price i)).trans (le_max_left _ _)
    · simp only [BoundAt,home,build,Sum.elim_inl,Sum.elim_inr,id]
      exact ((select_bound _ _ _).trans (b.bound x)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · simp only [BoundAt,home,build,Sum.elim_inr]
      exact ((select_bound _ _ _).trans
        ((full_jacobian W s c (first_range W) p h).1 j)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · rintro (i|x|j) n hn
    · have t : deg n ≤ 2 := hn
      simp only [build,Sum.elim_inl,AbsoluteSeries.scale,low_zero 3 _ (by omega : deg n < 3),
        smul_zero]
    · exact low_zero 1 _ (Nat.lt_succ_of_le hn)
    · exact low_zero 1 _ (Nat.lt_succ_of_le hn)


end
end YMCS.Torus.Vacuum.Slice
