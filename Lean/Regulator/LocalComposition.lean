import AbsoluteComposition
import LocalPrediction

open Finset Metric
namespace YMCS.AbsoluteComposition
open AbsoluteSeries Evaluation SpatialCost RowSubstitution
open scoped Classical
noncomputable section
variable {X J Y : Type*} [PseudoMetricSpace Y] [Finite Y]

open MeanSeries

/-- The coefficients may have been constructed on the entire torus.
Discard inactive variables before applying the spatial norm. A ball
of radius D around the output replaces the diameter of the torus. -/
def Local (F : Series X) (b : X → Y) (y : Y) (D : ℝ) (f : (X → ℝ) → ℂ) :=
  (∀ (u : X → ℝ) (hu : ∀ i, |u i| ≤ 1), evaluate (unitPoint u hu) F = f u) ∧
    ∀ u v, (∀ i, dist (b i) y ≤ D → u i = v i) → f u = f v

def cut {Z : Type*} [Zero Z] (b : X → Y) (y : Y) (D : ℝ) (T : X → Z) (i : X) :=
  if dist (b i) y ≤ D then T i else 0

def center (b : X → Y) (y : Y) (D : ℝ) (i : X) :=
  if dist (b i) y ≤ D then b i else y

def place (b : X → Y) (y : Y) (D : ℝ) (F : Series X) (T : X → Series J) :=
  AbsoluteComposition.subst F (cut b y D T)

variable {b : X → Y} {y : Y} {D : ℝ} (p : J → Y) {r : ℝ} (hr : 0 ≤ r)
    {T S : X → Series J} {F : Series X} {f : (X → ℝ) → ℂ}

omit [Finite Y] in
lemma centers (b : X → Y) (y : Y) (h : 0 ≤ D) (i : X) :
    center b y D i ∈ closedBall y D := by
  rw [center,mem_closedBall]
  split
  · assumption
  · simpa using h

include hr

lemma trunc {a : ℝ} (ha : 0 ≤ a) (ht : ∀ i, cost (w p hr {b i}) (T i) ≤ a)
    (i : X) : cost (w p hr {center b y D i}) (cut b y D T i) ≤ a := by
  rw [cut,center]
  split
  · exact ht _
  · rw [zeroCost]; exact ha

theorem price (h : 0 ≤ D) (ht : ∀ i, cost (w p hr {b i}) (T i) ≤ 1) (F : Series X) :
    cost (w p hr {y}) (place b y D F T) ≤ Real.exp (r * (2*D)) * ‖F‖ := by
  have a : {y} ⊆ closedBall y D := Set.singleton_subset_iff.mpr (mem_closedBall_self h)
  exact (forget p hr a _).trans ((controls p hr _ _ F _ (centers b y h)
    (trunc p hr zero_le_one ht)).2.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (diam_closedBall h) hr))
      (norm_nonneg _)))

theorem perturb (h : 0 ≤ D) {q ε : ℝ} (qn : 0 ≤ q) (room : q < 1) (he : 0 ≤ ε)
    (hs : ∀ i, cost (w p hr {b i}) (S i) ≤ q)
    (ht : ∀ i, cost (w p hr {b i}) (T i) ≤ 1)
    (hd : ∀ i, cost (w p hr {b i}) (S i - T i) ≤ ε) (F : Series X) :
    cost (w p hr {y}) (place b y D F S - place b y D F T) ≤
      Real.exp (r * (2*D)) * ‖F‖ * (ε/(1-q)) := by
  have a : {y} ⊆ closedBall y D := Set.singleton_subset_iff.mpr (mem_closedBall_self h)
  have e (i) : cost (w p hr {center b y D i}) (cut b y D S i - cut b y D T i) ≤ ε := by
    simp only [cut,center]
    split
    · exact hd i
    · rw [sub_self,zeroCost]; exact he
  refine (forget p hr a _).trans ((AbsoluteComposition.variation p hr _ _ F _ _
    (centers b y h) room he (trunc p hr qn hs) (trunc p hr zero_le_one ht) e).trans ?_)
  have h1 := sub_pos.mpr room
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (diam_closedBall h) hr))
    (norm_nonneg _)) (by positivity)

theorem correct (h : 0 ≤ D) (hl : Local F b y D f)
    (ht : ∀ i, cost (w p hr {b i}) (T i) ≤ 1)
    (v : Value (J →₀ ℕ)) (u : X → ℝ) (hu : ∀ i, |u i| ≤ 1)
    (e : ∀ i, evaluate v (T i) = (u i:ℂ)) :
    evaluate v (place b y D F T) = f u := by
  have hc (i) : |cut b y D u i| ≤ 1 := by
    rw [cut]
    split
    · exact hu i
    · norm_num
  refine (eval p hr _ _ F _ (centers b y h) (trunc p hr zero_le_one ht)
    v (unitPoint _ hc) ?_).trans ((hl.1 _ hc).trans (hl.2 _ _ ?_))
  · intro i
    rw [unitPoint,Occurrence.point]
    simp only [cut]
    split
    · exact e _
    · simp
  · intro i hi
    rw [cut,if_pos hi]

end
end YMCS.AbsoluteComposition
