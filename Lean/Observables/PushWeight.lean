import LadderScheme
import LiftInputs

/-!
# Bounding products on a rejected set in the actual compact integral
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open Real
variable {I J : Laws M} {x y c R B E D₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.ObservationGrid YMCS.Depth
variable {p : Setup l τ k} {γ ξ d C W : ℝ} {j : ℕ}

open YMCS.Torus.Cells
variable {s : ℝ} {I₀ J₀ : Laws (Cells.fine l M)} {S : CapScheme l τ k}

open YMCS.MarkedIntegral (Bounded)
variable {f : Field (Cells.fine l M) → ℂ} {g : Field M → ℂ}
variable {Q : Comparison.Cut l M} {r β ρ σ η : ℝ}


def PricedField (b : ℝ) (f : Field M → ℂ) := Measurable f ∧ ∀ U, ‖f U‖ ≤ b

lemma PricedField.integral (p : PricedField b g) (I : Laws M) :
    Integrable (fun U => g U * I.a U) (prior M) :=
  I.ia.bdd_mul p.1.aestronglyMeasurable (Eventually.of_forall p.2)

lemma PricedField.relax (p : PricedField b g) (h : b ≤ c) : PricedField c g :=
  ⟨p.1,fun U => (p.2 U).trans h⟩

def markedPush (Q : Comparison.Cut l M) (s : ℝ) (I : Laws (Cells.fine l M))
    (f : Field (Cells.fine l M) → ℂ) := Q.applyK s (fun U => f U * I.a U)

def absPush (l : ℕ+) (M : Shape) (s : ℝ) (I : Laws (Cells.fine l M)) :=
  (Comparison.Cut.whole l M).applyK s (fun U => ‖I.a U‖)

lemma abs_push (hs : 0 ≤ s) (I : Laws (Cells.fine l M)) (V : Field M) :
    ‖Q.applyK s I.a V‖ ≤ absPush l M s I V := by
  let t := Comparison.Cut.whole l M
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (Q.fiber hs I.ia V).norm (t.fiber hs I.ia.norm V) ?_)
  intro U
  simp only [norm_smul,Real.norm_of_nonneg (Q.nn s U V),smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [Comparison.Cut.K,Comparison.Cut.whole,mul_one]
  exact mul_le_of_le_one_right (Comparison.Cut.kernel_nn _ _ _) (Q.hi _ _)

lemma priced_push (hs : 0 ≤ s) (p : PricedField b f)
    (I : Laws (Cells.fine l M)) (V : Field M) :
    ‖markedPush Q s I f V‖ ≤ b * absPush l M s I V := by
  let t := Comparison.Cut.whole l M
  rw [absPush,Comparison.Cut.applyK,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (Q.fiber hs (p.integral I) V).norm ((t.fiber hs I.ia.norm V).const_mul b) ?_)
  intro U
  simp only [norm_smul,Real.norm_of_nonneg (Q.nn s U V),smul_eq_mul,norm_mul]
  rw [mul_left_comm b]
  apply mul_le_mul _ (mul_le_mul_of_nonneg_right (p.2 U) (norm_nonneg _))
    (by positivity) (t.nn _ _ _)
  simp only [t,Comparison.Cut.K,Comparison.Cut.whole,mul_one]
  exact mul_le_of_le_one_right (Comparison.Cut.kernel_nn _ _ _) (Q.hi _ _)

lemma loss_integral (hs : 0 ≤ s) (I : Laws (Cells.fine l M)) (t : Comparison.Test M) :
    (∫ V, t.w V * absPush l M s I V ∂prior M) =
      (Test.back (Comparison.Cut.whole l M) hs t).variation I := by
  rw [Test.variation]
  simp only [absPush]
  simpa only [smul_eq_mul,mul_comm] using Test.adjoint (Comparison.Cut.whole l M)
    t hs I.ia.norm

lemma cut_record (Q : Comparison.Cut l M) (hs : 0 ≤ s)
    (I : Laws (Cells.fine l M)) (h : PricedField b f) :
    (∫ V, markedPush Q s I f V ∂prior M) =
      ∫ U, (Test.back Q hs (Test.sure M)).w U • (f U*I.a U) ∂prior (Cells.fine l M) := by
  simpa only [markedPush,Test.sure,one_smul] using
    Test.adjoint Q (Test.sure M) hs (h.integral I)

lemma rejection_pay (Q : Comparison.Cut l M) (hs : 0 ≤ s)
    (I : Laws (Cells.fine l M)) (h : PricedField b f) :
    ‖I.probe f - ∫ V, markedPush Q s I f V ∂prior M‖ ≤ b * (Q.fail hs).variation I := by
  let t := Test.back Q hs (Test.sure M)
  have a := h.integral I
  have v : Integrable (fun U => t.w U • (f U*I.a U)) (prior (Cells.fine l M)) :=
    a.bdd_smul _ t.meas.aestronglyMeasurable (Eventually.of_forall t.bdd)
  rw [Laws.probe,cut_record Q hs I h,← integral_sub a v,Test.variation,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (a.sub v).norm
    (((Q.fail hs).weight I.ia.norm).const_mul _) ?_)
  intro U
  have e : f U*I.a U - t.w U • (f U*I.a U) = (Q.fail hs).w U • (f U*I.a U) := by
    rw [Q.complement hs,sub_smul,one_smul]
  simp only [e,norm_smul,Real.norm_of_nonneg ((Q.fail hs).lo U),norm_mul]
  rw [mul_comm ((Q.fail hs).w U),mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.2 U) (mul_nonneg (norm_nonneg _) ((Q.fail hs).lo U))

#print axioms PricedField.integral
#print axioms PricedField.relax
#print axioms abs_push
#print axioms priced_push
#print axioms loss_integral
#print axioms cut_record
#print axioms rejection_pay

end YMCS.Marked.XJ.Match.Compatible
