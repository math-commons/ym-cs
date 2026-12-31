import LoopMarkedOrigin
import LoopMarkedRayOrder
import LoopMarkedCoordinates
/-!
# A single high coordinate at zero retained field

A constant colour half-turn takes a pulse to its negative. A radial
first derivative on that line reads exactly one mixed-series entry.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.Occurrence YMCS.Degrees YMCS.Evaluation
open Slice.BoundMarks (Live)
variable {l : ℕ+} {M : Shape} {J : Type} {m H ε r : ℝ}

lemma single_slot {I : Type} {n : I →₀ ℕ} (h : deg n = 1) :
    ∃ i, n = Finsupp.single i 1 := by
  obtain ⟨⟨i,k⟩,eq⟩ := Finset.card_eq_one.mp h
  have q (j : I) (a : ℕ) (ha : a < n j) : j = i ∧ a = k := by
    have e : (⟨j,a⟩ : Σ _ : I, ℕ) ∈ AbsoluteComposition.slots n :=
      mem_sigma.mpr ⟨Finsupp.mem_support_iff.mpr (show n j ≠ 0 by omega),mem_range.mpr ha⟩
    rw [eq,mem_singleton] at e
    cases e
    exact ⟨rfl,rfl⟩
  have u : (⟨i,k⟩ : Σ _ : I, ℕ) ∈ AbsoluteComposition.slots n := by simp [eq]
  have hk := mem_range.mp (mem_sigma.mp u).2
  change k < n i at hk
  refine ⟨i,?_⟩
  ext j
  rw [Finsupp.single_apply]
  by_cases E : i = j
  · subst j
    rw [if_pos rfl]
    have q₀ := (q i 0 (by omega)).2
    by_contra ne
    have q₁ := (q i 1 (by omega)).2
    omega
  rw [if_neg E]
  by_contra ne
  exact E (q j 0 (by omega)).1.symm

lemma origin_power {I : Type} {n : I →₀ ℕ} (h : n ≠ 0) : power (fun _ => (0:ℂ)) n = 0 := by
  obtain ⟨i,a⟩ := Finsupp.support_nonempty_iff.mpr h
  exact prod_eq_zero a (zero_pow (Finsupp.mem_support_iff.mp a))

def impulse (e : Slot l M) (r : ℝ) : Modes l M := r • pulse e.1 e.2

lemma impulse_box (e : Slot l M) (hr : 0 ≤ r) :
    impulse e r ∈ Gibbs.box (Free l M) r := by
  intro i
  rw [mem_closedBall,dist_zero_right]
  have v : ‖unit e.2‖ = 1 := by
    have t : ‖unit e.2‖^2 = 1 := by simp [unit,EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg (unit e.2)]
  simp only [impulse,Pi.smul_apply,pulse]
  split <;> simp [norm_smul,v,abs_of_nonneg hr,hr]

lemma impulse_flip (e : Slot l M) : ∃ g : SU, ∀ r, act g (impulse e r) = -impulse e r := by
  obtain ⟨b,hb⟩ := exists_ne e.2
  refine ⟨halfturn b, fun r => ?_⟩
  funext i
  simp only [act,impulse,Pi.smul_apply,Pi.neg_apply,pulse,map_smul]
  split <;> simp [turn_generator,Ne.symm hb]

lemma power_pulse (s : Scale l m H) (e f : Slot l M) :
    power (fun i => (highArgument (scaleHigh s) ε (impulse e r) i:ℂ))
      (Finsupp.single f 1) = if e = f then ((ε / scaleHigh s * r : ℝ):ℂ) else 0 := by
  simp only [YMCS.Occurrence.power,Finsupp.prod_single_index,pow_one,pow_zero]
  rcases e with ⟨i,a⟩
  rcases f with ⟨j,b⟩
  by_cases e : i = j <;> by_cases h : a = b <;>
    simp [impulse,highArgument,pulse,unit,e,h]

#print axioms impulse_flip
#print axioms power_pulse
end YMCS.Torus.WilsonLoop.Marked.Ball
end
