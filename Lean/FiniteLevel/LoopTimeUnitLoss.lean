import LoopTimeUnitDerivative
/-!
# Finite loss tests for contact in the Wilson sector
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

open Transfer

def loss (S : Data) (v : TestWord) (n : ℕ) :=
  (fourth S v 0).re - (fourth S v (width n)).re

namespace Model
variable [CompleteSpace E] (A : Model S E) (v : TestWord)

lemma loss_limit : Tendsto (loss S v) atTop
    (𝓝 ((distribution A.flow (A.probe v)).real (atom 0))) :=
  (A.fourth_contact v).comp width_down

include A

lemma fourth_monotone : Antitone (fun t => (fourth S v t).re) := by
  intro s t h
  have e (r : ℝ≥0) : (fourth S v r).re =
      ‖A.flow.T (r/2) (unprojected A.flow (A.probe v))‖^2 := by
    rw [A.fourth_entry,← echo_norm,add_halves]
  simp only [e]
  exact pow_le_pow_left₀ (norm_nonneg _) (CommonTime.decreasing _
    (div_le_div_of_nonneg_right h (by positivity)) _) _

lemma loss_decreasing : Antitone (loss S v) := by
  intro m n p
  have e : width n ≤ width m := by
    exact one_div_le_one_div_of_le (by positivity : 0 < (m:ℝ≥0)+1)
      (add_le_add_left (Nat.cast_le.mpr p) 1)
  exact sub_le_sub_left (A.fourth_monotone v e) _

lemma contact_le_loss (n : ℕ) :
    (distribution A.flow (A.probe v)).real (atom 0) ≤ loss S v n :=
  le_of_tendsto (A.loss_limit v) ((eventually_ge_atTop n).mono fun _ p => A.loss_decreasing v p)

theorem loss_iff : NoJump S ↔ ∀ v : TestWord, ∀ ε : ℝ, 0 < ε → ∃ n, loss S v n < ε := by
  rw [A.countable_atoms]
  constructor
  · intro h a ε e
    have y := A.loss_limit a
    have q : (distribution A.flow (A.probe a)).real (atom 0) = 0 := by
      rw [measureReal_eq_zero_iff,h a]
    rw [q] at y
    exact (y.eventually_lt_const e).exists
  intro h a
  rw [← measureReal_eq_zero_iff]
  by_contra! e
  obtain ⟨n,k⟩ := h a _ (lt_of_le_of_ne measureReal_nonneg (Ne.symm e))
  exact k.not_ge (A.contact_le_loss a n)

variable {I : Type} {G : Grid I} {D : Grid.RowsAt I} {f : Filter I} [f.NeBot]

theorem no_derivative_loss (h : G.RowLimit f S D) :
    NoJump S ↔ ∀ v : TestWord,
      Tendsto (G.slopeAt D v (fun _ => 0)) f (𝓝 (‖imageTrial A.flow (A.probe v)‖^2)) := by
  rw [A.countable_atoms]
  constructor
  · intro k w
    have e := h.derivative_norm w A
    have q : (distribution A.flow (A.probe w)).real (atom 0) = 0 := by
      rw [measureReal_eq_zero_iff,k w]
    rwa [q,add_zero] at e
  intro k w
  have z := tendsto_nhds_unique (h.derivative_norm w A) (k w)
  rwa [add_eq_left,measureReal_eq_zero_iff] at z

theorem loss_finite (h : G.RowLimit f S D) :
    NoJump S ↔ ∀ v : TestWord, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ᶠ j in f, G.lossAt D v n j ≤ ε := by
  rw [A.loss_iff]
  constructor
  · intro k w ε p
    obtain ⟨n,e⟩ := k w ε p
    exact ⟨n,((h.loss w n).eventually_lt_const e).frequently.mono fun _ b => b.le⟩
  intro k w ε p
  obtain ⟨n,e⟩ := k w (ε/2) (by positivity)
  exact ⟨n,(le_of_tendsto_of_tendsto_of_frequently (h.loss w n) tendsto_const_nhds e).trans_lt
    (half_lt_self p)⟩

end Model

#print axioms Model.loss_limit
#print axioms Model.fourth_monotone
#print axioms Model.loss_decreasing
#print axioms Model.contact_le_loss
#print axioms Model.loss_iff
#print axioms Model.no_derivative_loss
#print axioms Model.loss_finite

end YMCS.Torus.WilsonLoop.Time
