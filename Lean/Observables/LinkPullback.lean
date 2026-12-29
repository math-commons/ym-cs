import LinkDistance

/-!
# Exact representation of the coarse centered product on the fine field alone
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

open YMCS.Torus.Vacuum.Slice YMCS.Torus.Prediction Angular
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos, kernel → noiseKernel
open ProbabilityTheory
open scoped ENNReal
variable {f g : Field M → ℂ} {U : Field (Cells.fine l M)}

open YMCS.Ward.Path
variable {δ : ℝ}


/-- The only averaging still in this function involves one clover. -/
def smoothed (l : ℕ+) (M : Shape) (s : ℝ) (A : Locations n) (P : Fin n → Label)
    (i : Fin n) (U : Field (Cells.fine l M)) :=
  averaged s (fieldAt M A P i) (Vacuum.predict l M U)

lemma smoothed_meas (l : ℕ+) (M : Shape) (s : ℝ) (A : Locations n) (P : Fin n → Label)
    (i : Fin n) : Measurable (smoothed l M s A P i) := by
  letI := noise_field_prob M s
  have h : Continuous (fun t : Field M × Field M => fieldAt M A P i (t.2*t.1)) :=
    (Y_continuous 1 _ _).comp (continuous_snd.mul continuous_fst)
  have q : Measurable (averaged s (fieldAt M A P i)) :=
    h.stronglyMeasurable.integral_prod_right.measurable
  exact q.comp (meas_predict _ _)

lemma smoothed_cap (l : ℕ+) (M : Shape) (s : ℝ) (A : Locations n) (P : Fin n → Label)
    (i : Fin n) (U : Field (Cells.fine l M)) : ‖smoothed l M s A P i U‖ ≤ 4 := by
  letI := noise_field_prob M s
  unfold smoothed averaged
  refine (norm_integral_le_of_norm_le_const (C:=4) (ae_of_all _ fun _ =>
    field_cap _ _ _ _ _)).trans ?_
  simp

def fluct (I : Laws M) (F : ℝ) (f : Field M → ℂ) (U : Field M) :=
  ((4:ℂ)*((F:ℂ)/4)^4) * (f U - I.normalizedProbe f)

lemma coarse_factor (s : ℝ) (hs : 0 ≤ s) (I : Laws (Cells.fine l M))
    (F : ℝ) (A : Locations n) (P : Fin n → Label) (i : Fin n) (U : Field (Cells.fine l M)) :
    averaged s (scaledField A P F (I.out (Cut.whole l M) hs) i) (Vacuum.predict l M U) =
      fluct I F (smoothed l M s A P i) U := by
  have t : Continuous (fieldAt M A P i) := Y_continuous 1 _ _
  change averaged s (fun V => 4*((F:ℂ)/4)^4 * (fieldAt M A P i V -
      (I.out (Cut.whole l M) hs).normalizedProbe (fieldAt M A P i))) _ = _
  rw [noisy_probe hs t]
  rw [averaged,integral_const_mul]
  exact congrArg (_ * ·) (average_sub s t _ _)

theorem coarse_word (hs : 0 ≤ s) (I : Laws (Cells.fine l M))
    (F : ℝ) (P : Fin n → Label) (h : Apart M A) :
    word A P F (I.out (Cut.whole l M) hs) =
      I.normalizedProbe (fun U => ∏ i, fluct I F (smoothed l M s A P i) U) := by
  let J := I.out (Cut.whole l M) hs
  have w (i) : UsesLinks (stencilLinks M A i) (scaledField A P F J i) := by
    intro U V k
    rw [scaledField,scaledField,uses_stencil _ _ _ _ _ _ k]
  have c := field_cont A P F J
  rw [← word_fields,noisy_probe hs (continuous_finsetProd _ fun i _ => c i)]
  congr 1
  funext U
  rw [average_factors s w c h]
  exact prod_congr rfl fun i _ => coarse_factor s hs _ _ _ _ i _

lemma forward_word (I : Laws (Cells.fine l M)) (F τ : ℝ) (P : Fin n → Label) (h : Apart M A) :
    forwardWord l τ M A P F I =
      I.normalizedProbe (fun U => ∏ i, fluct I (l.val*F)
        (fieldAt (Cells.fine l M) A P i) U) -
      I.normalizedProbe (fun U => ∏ i, fluct I F (smoothed l M (max (F/τ) 0) A P i) U) := by
  rw [forwardWord,coarse_word _ _ _ _ h,← word_fields]
  rfl

#print axioms smoothed_meas
#print axioms smoothed_cap
#print axioms coarse_factor
#print axioms coarse_word
#print axioms forward_word

end YMCS.Marked.XJ.Match.Compatible
