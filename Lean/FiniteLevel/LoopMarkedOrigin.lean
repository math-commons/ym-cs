import LoopMarkedSchur
import LoopMarkedPairMove
import HighReversal

/-!
# Constant color covariance of the actual core displacement at the identity
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)

include mv

lemma previous (g : SU) :
    Previous (l:=l) (M:=M) (normalizedAction β A) (E.center (expPoint t 0)) (fun _ => g) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,core,_,cover,_⟩ := mv.data
  have h := cover.2.2 (u:=(0:AngleSlot M → ℝ)) (by simpa using cover.1)
  exact core.kinetic.matched.2.2.2 _ _ h (by rw [exp_zero,fixed_constant]; rwa [exp_zero] at h)

lemma rotated (W : CoreForm E t 0) (g : SU) (X : Modes l M) :
    Slice.offset W ε (act g X) =
      change l M (fun _ => g) (Slice.offset W ε X) := by
  let u := E.center (expPoint t 0)
  have p := previous mv g
  have k : ∀ W' : Form (Slice.bare l M τ (normalizedAction β A)
      (rotate (fun _ => g) (expPoint t (0:AngleSlot M → ℝ))) (rotate (fun _ => g) u)),
      Slice.offset W' ε (act g X) =
        change l M (fun _ => g) (Slice.offset W ε X) :=
    fun W' => offset_pair W W' p ε X
  have k₁ : rotate (fun _ => g) (expPoint t (0:AngleSlot M → ℝ)) = expPoint t 0 := by
    rw [exp_zero,fixed_constant]
  have k₂ : rotate (fun _ => g) u = u := by
    unfold u
    rw [exp_zero,center_one,fixed_constant]
  rw [k₁,k₂] at k
  exact k W

lemma moved (W : CoreForm E t 0) (g : SU) (X : Modes l M) :
    displaced W ε (act g X) = rotate (fun _ => g) (displaced W ε X) := by
  rw [displaced,rotated mv,displaced]
  have k := Slice.raw (l:=l) (M:=M) (U:=E.center (expPoint t 0)) (fun _ => g)
    (Slice.offset W ε X).ofLp
  have h : rotate (expand l M (fun _ => g)) (E.center (expPoint t 0)) =
      E.center (expPoint t 0) := by
    change rotate (fun _ => g) _ = _
    rw [exp_zero,center_one,fixed_constant]
  rw [h] at k
  exact k

#print axioms previous
#print axioms rotated
#print axioms moved
end YMCS.Torus.WilsonLoop.Marked.Ball

