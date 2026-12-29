import CapWord

/-!
# Uniform exponentially accurate removal of the exterior for each fixed demand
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


/-- Retain the exact effective action with the common final flatness test.
The comparison here is unmarked. -/
def Retains (p : Setup l τ k) (γ ξ d : ℝ) (M : Shape) (F : ℝ) (j : ℕ) (J : Laws M) :=
  ReadAt p γ ξ M F j J ∧ CapBudget (outputLaw l τ k j F M) (J.inner p.r₀) (d*F)

def ReturnsWords (p : Setup l τ k) (γ ξ d : ℝ) (n : ℕ) (V : ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ z : ℝ, 0 < z ∧ ∀ᶠ F : ℝ in atTop,
    ∀ M : Shape, F ∈ ObservationWindow a V M → ∀ j : ℕ,
      (∃ J, Retains p γ ξ d M F j J) ∧
      (∃ x K, 5 ≤ x ∧ 5 ≤ d*F ∧ CapBudget (outputLaw l τ k j F M) K x ∧
         wordCost n F x (d*F) ≤ exp (-(z*F))) ∧
      ∀ J, Retains p γ ξ d M F j J → (J.inner p.r₀).trace ≠ 0 ∧
        ∀ (A : Locations n) (P : Fin n → Label),
          ‖outputWord l τ k M A P (F,j) - word A P F (J.inner p.r₀)‖ ≤ exp (-(z*F))

lemma two_budgets (r : ReturnControl p γ ξ W (64*d) C) (q : 0 < b)
    (u : b ≤ d) (v : 0 < V) (t : V ≤ W) (e : 2* |C| *V ≤ b)
    (h : 0 < a) :
    ∀ᶠ F : ℝ in atTop, ∀ M : Shape, F ∈ ObservationWindow a V M → ∀ j : ℕ,
      (∃ J, Retains p γ ξ d M F j J) ∧
      ∃ K, CapBudget (outputLaw l τ k j F M) K (b*windowFraction a*F) := by
  obtain ⟨A,i,y⟩ := r _ h
  filter_upwards [y,budget_for a h q e v i p.base] with F g w M o j
  have f : 0 < F := o.1
  have m : WindowSize a W F M := ⟨o.2.1,o.2.2.trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right v.le (min_le_left _ _)).trans t) (by positivity))⟩
  have x := w M o.2
  have a₀ : b*windowFraction a*F ≤ d*F := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right q.le (min_le_left _ _)).trans u) f.le
  have y₀ : exp (-(64*d/8*F)) ≤ exp (-(8*(d*F))) := le_of_eq (by ring_nf)
  obtain ⟨J,U,Y⟩ := g M m j _ y₀ (x.trans a₀)
  obtain ⟨K,_,Z⟩ := g M m j _ (rate_saved h (by linarith only [u]) q f) x
  exact ⟨⟨J,U,Y⟩,_,Z⟩

theorem return_words (r : ReturnControl p γ ξ W (64*d) C) (q : 0 < d)
    (w : 0 < W) (n : ℕ) : ∃ V : ℝ, 0 < V ∧ ReturnsWords p γ ξ d n V := by
  let b := d/((n:ℝ)+1)
  have a₀ : 0 < (n:ℝ)+1 := by positivity
  have u : b ≤ d := div_le_self q.le (by simp)
  have t : 0 < b := div_pos q a₀
  obtain ⟨V,v,h,e⟩ := ledger_radius w t C
  refine ⟨V,v,?_⟩
  intro a i
  let B := b*windowFraction a
  have f : 0 < B := mul_pos t (fraction_pos i)
  have g : ((n:ℝ)+1)*B ≤ d := by
    rw [show ((n:ℝ)+1)*B = d * windowFraction a by
      unfold B b; rw [← mul_assoc,mul_div_cancel₀ _ a₀.ne']]
    exact mul_le_of_le_one_right q.le (min_le_left _ _)
  refine ⟨((n:ℝ)+1)*B,mul_pos a₀ f,?_⟩
  filter_upwards [two_budgets r t u v h e i,higher 5 f,higher 5 q,word_decay n f]
    with F m h₁ h₂ h₃ M o j
  obtain ⟨z,K,y⟩ := m M o j
  have c₀ : ((n:ℝ)+1)*(B*F) ≤ d*F := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right g (show 0 < F from o.1).le
  have w₀ : wordCost n F (B*F) (d*F) ≤ exp (-(((n:ℝ)+1)*B*F)) := by
    rw [mul_assoc ((n:ℝ)+1)]
    refine le_trans ?_ h₃
    unfold wordCost
    gcongr
  exact ⟨z,⟨_,_,h₁,h₂,y,w₀⟩,fun _ D => ⟨(cap_pair D.2 h₂ h₁ y).1,
    fun A P => (cap_word D.2 y h₁ h₂ o.1 A P).2.trans w₀⟩⟩

#print axioms two_budgets
#print axioms return_words

end YMCS.Marked.XJ.Match.Compatible
