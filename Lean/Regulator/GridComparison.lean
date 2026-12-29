import ComparisonRoom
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

variable {m Λ D₁ q J₀ : ℝ}

namespace Retained
open Conversion YMCS.Ward
variable {s₀ : ℝ} (hs : 0 ≤ s₀)
variable (k₁ : ℤ) {m₁ H₁ : ℝ} (s₁ : Scale l m₁ H₁)
  (ds : Disk t J₀) (ang : J₀*t ≤ 1) (ht : 0 < τ)
  (dr : s₁.r ≤ r*(1/l.val))
variable {L₁ : ℝ} (ht₁ : 0 < t)

def Grid (l : ℕ+) (h : 0 < r) (t : ℝ) (k : ℤ) (C : ℝ) :=
  ∀ M, ∃ Y : AnalyticHistory.Family M, Eligible h t C Y ∧
    ∀ᶠ U in 𝓝 (1 : Field M),
      determinant k U ≠ 0 ∧ determinant k U * Complex.exp (sumAt Y (Link.angular (t/2) U)) =
        determinant k (spread l U)

def Desired (B : Branch l M β τ A) (t : ℝ) (k : ℤ) (Y : AnalyticHistory.Family M) :=
  ∀ᶠ U in 𝓝 (1 : Field M),
    determinant k U ≠ 0 ∧ determinant k (B.center U) ≠ 0 ∧
    determinant k U * Complex.exp (sumAt Y (Link.angular (t/2) U)) = determinant k (B.center U)

theorem ratio_add {Y Y' : AnalyticHistory.Family M}
    (a : Eligible h t K Y) (b : Eligible h t L₁ Y') :
    Eligible h t (K+L₁) (Y+Y') :=
  ⟨fits_plus a.1 b.1,Sequence.sum_eligible a.2 b.2⟩

theorem join (X : AnalyticHistory.Family M) (u : Eligible h t K X)
    (v : RelativeGerm t k₁ (spread l) B.center X) (z : Grid l h t k₁ L₁) :
    ∃ Y, Eligible h t (K+L₁) Y ∧ Desired B t k₁ Y := by
  obtain ⟨Y,a,b⟩ := z M
  refine ⟨X+Y,ratio_add h u a,?_⟩
  filter_upwards [v,b,Link.inside (M := M) (t/2)] with U d e hu
  refine ⟨e.1,d.2.1,?_⟩
  have q : sumAt (X+Y) (Link.angular (t/2) U) =
      sumAt Y (Link.angular (t/2) U) + sumAt X (Link.angular (t/2) U) := by
    simp only [sumAt,Pi.add_apply,← Scalar.read _ _ hu,map_add,sum_add_distrib]
    rw [add_comm]
  rw [q,Complex.exp_add,← mul_assoc,e.2,d.2.2]

theorem null_family (M : Shape) :
    Eligible h t 0 (0 : AnalyticHistory.Family M) ∧
      ∀ y, Scalar.value ((0 : AnalyticHistory.Family M) y) 0 = 0 := by
  have f (v : RealAngles M) (hv : Box v) (y) :
      Scalar.value ((0 : AnalyticHistory.Family M) y) v = 0 := by
    rw [← Scalar.read _ _ hv,Pi.zero_apply,map_zero]
  refine ⟨⟨fun y => by simp [zeroCost],⟨Set.univ,univ_mem⟩,?_⟩,f _ (by simp [Box])⟩
  exact fun v w z y => (f v z.1 y).trans (f w z.2.1 y).symm

theorem grid_zero (l : ℕ+) : Grid l h t 0 0 := by
  intro M
  refine ⟨0,(null_family h M).1,?_⟩
  filter_upwards [Link.inside (M := M) (t/2)] with U hv
  simp [determinant,sumAt,← Scalar.read _ _ hv]
end Retained
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
