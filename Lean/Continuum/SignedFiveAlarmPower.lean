import SignedFivePhysicalBatch
/-! Raw moments of the total number of failed faces on the whole outgoing torus. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}
variable {q : Mesh 1} {j : ℕ}

def failures (t : ℝ) (V : Field M) := ∑ e : Faces M, (Forest.badFace t e).w V

lemma failures_eq (t : ℝ) (m : ℕ) (V : Field M) :
    failures t V ^ m = ∑ e : Fin m → Faces M, (alarms t e).w V := by
  have h := Fintype.prod_sum (fun (_ : Fin m) (e : Faces M) => (Forest.badFace t e).w V)
  simpa only [failures,alarms,testProduct,prod_const,card_univ,Fintype.card_fin] using h

def tally (T : Field M → ℂ) (w : Field M → ℝ) := ∫ V, w V • T V ∂prior M

lemma test_integrable (T : Field M → ℂ) (h : Integrable T (prior M))
    (f : Comparison.Test M) : Integrable (fun V => f.w V • T V) (prior M) :=
  h.bdd_smul _ f.meas.aestronglyMeasurable (Eventually.of_forall
    (fun V => by rw [Real.norm_of_nonneg (f.lo V)]; exact f.hi V))

lemma power_integrable {T : Field M → ℂ} (h : Integrable T (prior M)) (t : ℝ) (m : ℕ) :
    Integrable (fun V => failures t V ^ m • T V) (prior M) := by
  simp only [failures_eq t m,Finset.sum_smul]
  exact integrable_finsetSum _ fun i _ => test_integrable _ h (alarms t i)

lemma tally_power {T : Field M → ℂ} (h : Integrable T (prior M)) (t : ℝ) (m : ℕ) :
    tally T (fun V => failures t V ^ m) = ∑ e : Fin m → Faces M, tally T (alarms t e).w := by
  simp only [tally,failures_eq t m,sum_smul]
  rw [integral_finsetSum _ (fun i _ => test_integrable _ h (alarms t i))]

end YMCS.Marked.Shell.LocalPhase
end
