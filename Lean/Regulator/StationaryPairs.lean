import ReadConverted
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

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

variable (p : 0 < t)
  (rr : ∀ z : Angular.R, Box z → Angular.undo (t • z) =
    YMCS.Ward.Link.rad (length (t • z)) • (t • z))
  (it : ConversionAt Angular.test (t/2) T) (ou : ConversionAt Angular.undo t U)
  (u : AngleSlot M → ℝ) (hu : Box u)

variable {Q : Background l M}
  (a : Rows (fineMark M) (fineMark M) hr c T) (bc : c ≤ 1)
  (pr : Rows loc (rawMark l M) hr d X) (m : d ≤ 1) (q : 0 ≤ d) (w : 0 ≤ c)
  (yn : ∀ i, ‖pass Q.angled X T i‖ ≤ 1)
  (S : AnalyticHistory.Map (fine l M) M)
  (link : S.rows = canonical (pass Q.angled X T) U)

def TrialAt (t : ℝ) (Q : Background l M) (X : Displacement l M)
    (u : AngleSlot M → ℝ) (V : Field (fine l M)) :=
  ∃ (x : Slot l M → ℝ) (v : AngleSlot (fine l M) → ℝ), Box x ∧
    (∀ i, evaluateReal (X i) (enter t u) = (x i:ℂ)) ∧
    readsAngles Q (enter t u) x v ∧ V = Vacuum.lift (atField t v)

def Pairs (D₁ : Domain (fine l M)) (D₂ : Domain M)
    (t : ℝ) (Q : Background l M) (X : Displacement l M) :=
  ∀ u w, Related D₂ (t/2) u w →
    ∃ (g : Frames (fine l M)) (V : Field (fine l M)),
      V ∈ D₁.carrier ∧ rotate g V ∈ D₁.carrier ∧
      TrialAt t Q X u (rotate g V) ∧ TrialAt t Q X w V

include p rr it ou a bc pr m q w yn link
theorem tested_trial (V : Field (fine l M)) (e : TrialAt t Q X u V) (h : Box u) :
    Box (YMCS.Ward.Link.angular (t/2) V) ∧
    ∀ i, YMCS.Ward.Scalar.value (S.rows i) u =
      (YMCS.Ward.Link.angular (t/2) V i:ℂ) := by
  obtain ⟨x,v,hx,f,k,rfl⟩ := e
  have y := enter_box it u h (fun i => (row_norm _ _ _ _ a i).trans bc)
  have g := from_trial hr p rr it ou u h x v a bc y hx f pr m q w k yn
  rw [← link] at g
  refine ⟨?_,g⟩
  intro i
  have z : ‖evaluate (unitPoint u h) (S.rows i)‖ ≤ 1 := (contract _ _).trans (S.bound i)
  change ‖evaluate (YMCS.Ward.Scalar.realTest u h) (S.rows i)‖ ≤ 1 at z
  rw [YMCS.Ward.Scalar.read,g,Complex.norm_real,Real.norm_eq_abs] at z
  exact z

theorem track {D₁ : Domain (fine l M)} {D₂ : Domain M}
    (e : Pairs D₁ D₂ t Q X) : Tracks D₁ D₂ (t/2) S := by
  intro u v k
  obtain ⟨g,V,d,h,f,z⟩ := e u v k
  obtain ⟨r₁,r₂⟩ := tested_trial hr p rr it ou u a bc pr m q w yn S link _ f k.1
  obtain ⟨s₁,s₂⟩ := tested_trial hr p rr it ou v a bc pr m q w yn S link _ z k.2.1
  exact ⟨_,_,⟨r₁,s₁,g,V,d,h,rfl,rfl⟩,r₂,s₂⟩

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
