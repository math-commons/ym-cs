import LoopMarkedJoin
import ProbeModes

/-!
# Returning the tagged logarithmic derivative to the physical clipped measure
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.Marked.XJ.Match.Compatible
variable {ι α β γ : Type} [LinearOrder ι]
    (V : Input ι α Colour.Triple ℂ) (W : Input ι β Colour.Triple ℂ)
    (U : Input ι γ Colour.Triple ℂ) (P : Parameters)

variable [Fintype ι] [Countable α] [Countable β] [Countable γ]

def source (v : α → ℂ) (X : ι → Colour.Triple) :=
  ∑' a, v a * V.term P X a

def partition (r : ℝ) (D : (ι → Colour.Triple) → ℂ) :=
  ∫ X, D X ∂Conditioned.product volume r

def response (r : ℝ) (D F : (ι → Colour.Triple) → ℂ) :=
  ∫ X, TiltProduct.law (Conditioned.product volume r) D X * F X
    ∂Conditioned.product volume r

def mix (v : α → ℂ) (w : β → ℂ) (z : γ → ℂ) := Sum.elim (Sum.elim v w) z

variable (s : Spare P) (v : α → ℂ) (w : β → ℂ) (z : γ → ℂ)
  (rv : Row V P) (rw : Distributed W P) (ru : Target U P)
  (hv : ∀ a, ‖v a‖ ≤ 1) (hw : ∀ a, ‖w a‖ ≤ 1) (hz : ∀ a, ‖z a‖ ≤ 1)

omit [Countable α] [Countable β] [Countable γ] in
theorem mix_disk (h₁ : ∀ a, ‖v a‖ ≤ 1) (h₂ : ∀ a, ‖w a‖ ≤ 1) (h₃ : ∀ a, ‖z a‖ ≤ 1) :
    ∀ a, ‖mix v w z a‖ ≤ 1 := by
  rintro ((a|a)|a)
  exact h₁ a
  exact h₂ a
  exact h₃ a

omit [Countable α] in
theorem source_sum (v : α → ℂ) (rv : Row V P) (hv : ∀ a, ‖v a‖ ≤ 1)
    (X : ι → Colour.Triple) : Summable (fun a => v a * V.term P X a) :=
  Summable.of_norm_bounded (terms V P (fixed V P rv) X).norm fun a =>
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hv a))

include rv rw hv hw

omit [Countable α] [Countable β] in
theorem source_join (X : ι → Colour.Triple) :
    source (join V W) P (Sum.elim v w) X = source V P v X + source W P w X := by
  exact Summable.tsum_sum (f := fun a => Sum.elim v w a * (join V W).term P X a)
    (source_sum V P v rv hv X) (source_sum W P w (rw.row W P) hw X)

def tag : (α ⊕ β) ⊕ γ → Option (Fin 1) := idTag (fun _ => 0)

omit [Countable α] [Countable β] [Countable γ] in
theorem density (X : ι ⊕ Fin 1 → Colour.Triple) :
    TagMoment.density (augmented V W U) (twice P s) tag (mix v w z) X =
    Complex.exp (source V P v (X ∘ left)) * Complex.exp (source W P w (X ∘ left)) := by
  rw [← Complex.exp_add,← source_join V W P v w rv rw hv hw]
  exact unchanged (join V W) U (fun _ => (0:Fin 1)) P (Sum.elim v w) z s X

omit rv rw hv hw [Countable α] [Countable β] [Countable γ] [Fintype ι] [LinearOrder ι] in
theorem inserted (X : ι ⊕ Fin 1 → Colour.Triple) :
    TagMoment.F (augmented V W U) (twice P s) tag (mix v w z) 0 X =
      source U P z (X ∘ left) := by
  refine (one_tag (join V W) U (fun _ => (0:Fin 1)) P (Sum.elim v w) z s X 0).trans ?_
  simp [separate,source]

include ru hz s
theorem nonzero [LinearOrder (ι ⊕ Fin 1)] :
    partition (P.δ/P.t) (fun X => Complex.exp (source V P v X) *
       Complex.exp (source W P w X)) ≠ 0 := by
  have h := mass (augmented V W U) (twice P s) right tag (mix v w z)
    (augmented_row V W U P s rv rw ru) (still_open _ s)
    (support (join V W) U (fun _ => (0:Fin 1))) (mix_disk v w z hv hw hz)
  have a : 0 < P.δ/P.t := div_pos (P.tp.trans_le P.td) P.tp
  unfold partition
  rw [← mode_project a (left (n:=1)) _]
  simp only [density V W U P s v w z rv rw hv hw] at h
  exact h

omit ru hz [Countable α] [Countable β] [Countable γ] in
theorem restore :
    LocalTag.moment (augmented V W U) (twice P s) tag volume 0 (mix v w z) =
      response (P.δ/P.t) (fun X => Complex.exp (source V P v X) *
        Complex.exp (source W P w X)) (source U P z) := by
  have a : 0 < P.δ/P.t := div_pos (P.tp.trans_le P.td) P.tp
  unfold response
  rw [mode_normalized a (left (n:=1)) _ _
    (TagMoment.density (augmented V W U) (twice P s) tag (mix v w z)) 1 one_ne_zero
    (fun X _ => by rw [one_mul,density V W U P s v w z rv rw hv hw])]
  simp only [LocalTag.moment,inserted V W U P s v w z]
  rfl

#print axioms source_sum
#print axioms source_join
#print axioms density
#print axioms inserted
#print axioms nonzero
#print axioms restore
end YMCS.Torus.WilsonLoop.Marked
