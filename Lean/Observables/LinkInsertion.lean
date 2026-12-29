import LinkSwitch

/-!
# Moment estimates with one changed mark, all on the same input field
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

open YMCS.MarkedIntegral (Bounded)
variable {φ ψ : Fin n → Field M → ℂ}


def price (F : ℝ) : ℂ := 4*((F:ℂ)/4)^4

def fineInput (l : ℕ+) (M : Shape) (A : Locations n) (P : Fin n → Label) (F : ℝ)
    (i : Fin n) (U : Field (Cells.fine l M)) :=
  price (l.val*F) * fieldAt (Cells.fine l M) A P i U

def coarseInput (l : ℕ+) (τ : ℝ) (M : Shape) (A : Locations n) (P : Fin n → Label)
    (F : ℝ) (i : Fin n) (U : Field (Cells.fine l M)) :=
  price F * smoothed l M (max (F/τ) 0) A P i U

def insertion (l : ℕ+) (τ : ℝ) (M : Shape) (A : Locations n) (P : Fin n → Label)
    (F : ℝ) (i : Fin n) :=
  switched (fineInput l M A P F) (coarseInput l τ M A P F) i

lemma fine_bound (l : ℕ+) (M : Shape) (A : Locations n) (P : Fin n → Label) (F : ℝ)
    (i : Fin n) : Bounded (fineInput l M A P F i) :=
  MarkedIntegral.product (bounded_scalar _ _)
    ⟨(Y_continuous 1 _ _).measurable,4,by norm_num,field_cap _ _ _ _⟩

lemma coarse_bound (l : ℕ+) (τ : ℝ) (M : Shape) (A : Locations n) (P : Fin n → Label)
    (F : ℝ) (i : Fin n) : Bounded (coarseInput l τ M A P F i) :=
  MarkedIntegral.product (bounded_scalar _ _)
    ⟨smoothed_meas _ _ _ _ _ _,4,by norm_num,smoothed_cap _ _ _ _ _ _⟩

lemma fluct_eq (I : Laws M) (F : ℝ) (f : Field M → ℂ) :
    centeredAt I (fun U => price F * f U) = fluct I F f := by
  funext U
  rw [centeredAt,read_scale,fluct,mul_sub]; rfl

theorem input_formula (I : Laws (Cells.fine l M)) (F τ : ℝ) (P : Fin n → Label)
    (h : Apart M A) :
    forwardWord l τ M A P F I = ∑ i, central I (insertion l τ M A P F i) := by
  rw [forward_word I F τ P h]
  unfold insertion
  rw [switch_expectation I (fine_bound l M A P F) (coarse_bound l τ M A P F)]
  unfold central raw fineInput coarseInput
  simp only [fluct_eq]

def weights (B E : ℝ) (i j : Fin n) := B * (if j = i then E else 1)

def WithShifts (I : Laws M) (φ : Fin n → Field M → ℂ) (w : Fin n → ℝ) :=
  ∃ z : Fin n → ℂ, ∀ T, ‖raw I (shifted φ z) T‖ ≤ ∏ j ∈ T, w j

lemma weight_product (B E : ℝ) (i : Fin n) : (∏ j, weights B E i j) = B^n * E := by
  unfold weights
  rw [prod_mul_distrib]
  simp

def ShiftEstimate (I : Laws (Cells.fine l M)) (F τ : ℝ) (A : Locations n)
    (P : Fin n → Label) (B E : ℝ) :=
  ∀ i, WithShifts I (insertion l τ M A P F i) (weights B E i)

theorem shift_price (t : I₀.trace ≠ 0) (h : Apart M A) (p : 0 ≤ B) (e : 0 ≤ E)
    (m : ShiftEstimate I₀ F τ A P B E) :
    ‖forwardWord l τ M A P F I₀‖ ≤ (n:ℝ)*(2^n*B^n)*E := by
  rw [input_formula I₀ F τ P h]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ _ : Fin n, 2^n*(B^n*E)) (sum_le_sum ?_) ?_)
  · intro i _
    obtain ⟨z,v⟩ := m i
    have a : ∀ j, 0 ≤ weights B E i j := fun j =>
      mul_nonneg p (by split <;> simp [e])
    rw [← weight_product B E i]
    exact shifted_center t (switch_bound (fine_bound _ _ _ _ _) (coarse_bound _ _ _ _ _ _) i) a v
  simp [mul_assoc]

#print axioms fine_bound
#print axioms coarse_bound
#print axioms fluct_eq
#print axioms input_formula
#print axioms weight_product
#print axioms shift_price

end YMCS.Marked.XJ.Match.Compatible
