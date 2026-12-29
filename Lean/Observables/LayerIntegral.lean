import JointTail

/-!
# Adjacent observation layers, with the complex weight retained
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

open YMCS.Torus.Cells
variable {s : ℝ} {I : Laws (Cells.fine l M)}


lemma test_int {f : Field M → ℂ} (c : Continuous f) {g : Field M → ℂ}
    (t : Integrable g (prior M)) : Integrable (fun U => f U * g U) (prior M) := by
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact t.bdd_mul c.aestronglyMeasurable (ae_of_all _ fun U => b U (Set.mem_univ _))

def pairRead (s : ℝ) (I : Laws (Cells.fine l M)) (f : Field (Cells.fine l M) → ℂ) (g : Field M → ℂ) :=
  (∫ V, g V * (Cut.whole l M).applyK s (fun U => f U * I.a U) V ∂prior M) / I.trace

lemma pair_int (hs : 0 ≤ s) (I : Laws (Cells.fine l M))
    {f : Field (Cells.fine l M) → ℂ} {g : Field M → ℂ} (c : Continuous f) (d : Continuous g) :
    Integrable (fun V => g V * (Cut.whole l M).applyK s (fun U => f U * I.a U) V)
      (prior M) := by
  let J := {I with a := fun U => f U * I.a U, ia := test_int c I.ia}
  exact test_int d (J.out (Cut.whole l M) hs).ia

lemma pair_fine (hs : 0 ≤ s) (I : Laws (Cells.fine l M))
    {f : Field (Cells.fine l M) → ℂ} (c : Continuous f) :
    pairRead s I f (fun _ => 1) = I.normalizedProbe f := by
  simp only [pairRead,one_mul,Cut.exact hs (test_int c I.ia)]
  rfl

lemma pair_coarse (hs : 0 ≤ s) (I : Laws (Cells.fine l M)) (g : Field M → ℂ) :
    pairRead s I (fun _ => 1) g = (I.out (Cut.whole l M) hs).normalizedProbe g := by
  have e : (I.out (Cut.whole l M) hs).trace = I.trace := Cut.exact hs I.ia
  rw [Laws.normalizedProbe,e]
  simp only [pairRead,one_mul]
  rfl

/-- One fine minus one coarse factor. The two unmarked functions are
products of the insertions that have already or have yet to change level. -/
def oneChange (s : ℝ) (I : Laws (Cells.fine l M)) (f p : Field (Cells.fine l M) → ℂ)
    (g q : Field M → ℂ) :=
  (∫ V, g V * (Cut.whole l M).applyK s
    (fun U => (p U - q V) * (f U * I.a U)) V ∂prior M) / I.trace

theorem one_change_eq (hs : 0 ≤ s) (I : Laws (Cells.fine l M))
    {f p : Field (Cells.fine l M) → ℂ} {g q : Field M → ℂ}
    (c : Continuous f) (d : Continuous p) (e : Continuous g) (r : Continuous q) :
    oneChange s I f p g q =
      pairRead s I (fun U => f U * p U) g - pairRead s I f (fun V => g V * q V) := by
  rw [oneChange,pairRead,pairRead,← sub_div,
    ← integral_sub (pair_int (f:=fun U => f U * p U) hs I (c.mul d) e) (pair_int (g:=fun V => g V * q V) hs I c (e.mul r))]
  apply congrArg (· / I.trace)
  apply integral_congr_ae
  filter_upwards with V
  have u := (Cut.whole l M).fiber hs (test_int (f:=fun U => f U*p U) (c.mul d) I.ia) V
  have v := (Cut.whole l M).fiber hs (test_int c I.ia) V
  rw [mul_assoc (g V),← mul_sub]
  apply congrArg (g V * ·)
  rw [Cut.applyK,Cut.applyK,Cut.applyK,← integral_const_mul,← integral_sub u (v.const_mul _)]
  apply integral_congr_ae
  filter_upwards with U
  simp only [Complex.real_smul]
  ring

#print axioms test_int
#print axioms pair_int
#print axioms pair_fine
#print axioms pair_coarse
#print axioms one_change_eq

end YMCS.Marked.XJ.Match.Compatible
