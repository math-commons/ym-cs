import AxialAverage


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

def price (l : ℕ+) (r c b₁ : ℝ) := Real.exp (r*2)*c + Real.exp (r*1)*extra l r b₁

include hr in
lemma iterate (g : Bends A r b₁) (f : Ready U A r c) (outside : i ∉ U) :
    Ready (insert i U) (turn A (gaugeAt i A)) r (price l r c b₁) := by
  intro y e j
  obtain ⟨a,b⟩ := interpolate_bound hr y i j A outside f e
  rw [show turn A (gaugeAt i A) = interp i A + err i A by rw [err,add_sub_cancel]]
  constructor
  · intro t
    have p := bend_nn A g
    have u : 0 ≤ extra l r b₁ := by unfold extra; positivity
    have z : 1 ≤ Real.exp (r*1) := Real.one_le_exp (by positivity)
    simp only [Pi.add_apply]
    exact (plus _ _ _).trans (add_le_add (a t)
      ((error_bound hr _ _ _ _ g).trans (le_mul_of_one_le_left u z)))
  intro t
  rw [avg_add]
  exact (plus _ _ _).trans (add_le_add (b t) (avg_error hr _ _ _ _ g))

def costAt (l : ℕ+) (r c b₁ : ℝ) : ℕ → ℝ
  | 0 => c
  | n+1 => price l r (costAt l r c b₁ n) b₁

include hr in
lemma on_axes (g : Bends A r b₁) (f : Ready ∅ A r c) (U : Finset Axis) :
    ∃ p, (∀ y, p (start l y) = 0) ∧
      Ready U (turn A p) r (costAt l r c b₁ U.card) := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨0,fun _ => rfl,?_⟩
    have z : turn A 0 = A := by funext x i; simp [turn]
    rw [z,card_empty,costAt]
    exact f
  | @insert i U e ih =>
    obtain ⟨p,q,h⟩ := ih
    have w : Bends (turn A p) r b₁ := by
      intro x j k
      rw [same_curl]
      exact g _ _ _
    refine ⟨p+gaugeAt i (turn A p),?_,?_⟩
    · intro y
      rw [Pi.add_apply,q,fixed _ _ _ (root_at y i),zero_add]
    rw [← combine,card_insert_of_notMem e,costAt]
    exact iterate hr i _ w h e

theorem interpolate (hr : 0 ≤ r) (g : Bends A r b₁)
    (f : ∀ y j, mass l r (start l y) (avg (start l y) j A) ≤ c) :
    ∃ p, (∀ y, p (start l y) = 0) ∧
      ∀ x i, mass l r x (turn A p x i) ≤ costAt l r c b₁ 3 := by
  have t : Ready ∅ A r c := by
    intro x e j
    have w : Root l M x := fun i => e i (by simp)
    refine ⟨by simp,fun _ => ?_⟩
    simpa only [corner_of_root w] using f (parent l M x) j
  obtain ⟨p,q,z⟩ := on_axes hr A g t univ
  refine ⟨p,q,fun x i => ?_⟩
  simpa only [card_univ,Axis,Fintype.card_fin] using
    (z x (by intro i e; simp at e) i).1 (mem_univ i)

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
