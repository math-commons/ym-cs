import CapScheme

/-!
# Compare adjacent observations using a single retained input law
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


lemma budget_forward (p : CapBudget I₀ J₀ x) (hs : 0 ≤ s) :
    CapBudget (I₀.out (Cut.whole l M) hs) (J₀.out (Cut.whole l M) hs) x := by
  have t : (I₀.out (Cut.whole l M) hs).trace = I₀.trace := Cut.exact hs I₀.ia
  constructor
  · rw [t]; exact p.nz
  · rw [t]
    exact (div_le_div_of_nonneg_right (Laws.full hs J₀) (norm_nonneg _)).trans p.cost
  rw [t]
  have m := apply_ratio hs 1 1 I₀ J₀
  simp only [one_smul,← sub_density,density_mass] at m
  exact (div_le_div_of_nonneg_right m (norm_nonneg _)).trans p.error

def forwardWord (l : ℕ+) (τ : ℝ) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (F : ℝ) (I : Laws (Cells.fine l M)) :=
  word A P (l.val*F) I -
    word A P F (I.out (Cut.whole l M) (le_max_right (F/τ) 0))

lemma lower_price (a : 0 < F) (l : ℕ+) (x y : ℝ) (n : ℕ) :
    wordCost n F x y ≤ wordCost n (l.val*F) x y := by
  have h : F ≤ (l.val:ℝ)*F := le_mul_of_one_le_left a.le (by
    exact_mod_cast (show 1 ≤ l.val from l.pos))
  unfold wordCost
  gcongr

lemma cap_forward (h : CapBudget I₀ J₀ y) {K : Laws (Cells.fine l M)} (m : CapBudget I₀ K x)
    (p : 5 ≤ x) (w : 5 ≤ y) (z : 0 < F) (A : Locations n) (P : Fin n → Label) (τ : ℝ) :
    ‖forwardWord l τ M A P F I₀ - forwardWord l τ M A P F J₀‖ ≤
      2*wordCost n (l.val*F) x y := by
  let u := le_max_right (F/τ) 0
  rw [forwardWord,forwardWord,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le ..).trans (add_le_add
    (cap_word h m p w (by positivity) A P).2
    ((cap_word (budget_forward h u) (budget_forward m u) p w z A P).2.trans
      (lower_price z l _ _ _)))

def included (S : CapScheme l τ k) (M : Shape) (F : ℝ) (j : ℕ) (J : Laws M) :=
  Retains S.setup S.rate S.bound S.saving M F j J

def localCostAt (S : CapScheme l τ k) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (F : ℝ) (J : Laws (Cells.fine l M)) :=
  forwardWord l τ M A P F (J.inner S.setup.r₀)

lemma cap_forward_all (r : ReturnsWords S.setup S.rate S.bound S.saving n V)
    (h : 0 < a) :
    ∃ z : ℝ, 0 < z ∧ ∀ᶠ F : ℝ in atTop,
      ∀ M : Shape, F ∈ ObservationWindow a V M → ∀ j : ℕ,
        (∃ J, included S (Cells.fine l M) (l.val*F) j J) ∧
        ∀ J, included S (Cells.fine l M) (l.val*F) j J →
          (J.inner S.setup.r₀).trace ≠ 0 ∧
          ∀ (A : Locations n) (P : Fin n → Label),
            ‖forwardWord l τ M A P F (outputLaw l τ k j (l.val*F) (Cells.fine l M)) -
              localCostAt S M A P F J‖ ≤ 2*exp (-(z*F)) := by
  obtain ⟨x,p,w⟩ := r _ h
  refine ⟨x*l.val,by positivity,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop (show (0:ℝ) < l.val by positivity)).eventually w]
    with F y M o j
  have q : 0 < F := o.1
  obtain ⟨i,⟨b,K,c,d,g,e⟩,t⟩ := y (Cells.fine l M) ⟨by positivity,enlarge_window o.2 l⟩ j
  refine ⟨i,fun J u => ⟨(t _ u).1,fun A P => ?_⟩⟩
  rw [mul_assoc x]
  exact (cap_forward u.2 g c d q A P τ).trans (mul_le_mul_of_nonneg_left e (by norm_num))

#print axioms budget_forward
#print axioms lower_price
#print axioms cap_forward
#print axioms cap_forward_all

end YMCS.Marked.XJ.Match.Compatible
