import StripDamping
/-! The damped test as a sufficient local input, and its converse from a separated difference. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {d : ℕ} {μ h : ℝ} {g : ℝ → ℝ} {S : Spectrum F}
  {L : ℕ → ℝ} {P : ℕ → MatrixEntries}

open MeasureTheory
variable {τ α B : ℝ} {ν : FiniteMeasure Heat}

def probe (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries) (μ h τ : ℝ) (n : ℕ) :=
  testValue (entry (P n) (states S L n) μ h (L n)) (shifted (states S L n) μ) τ

def Persists (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries) (μ h τ : ℝ) :=
  ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop, α ≤ probe S L P μ h τ n

theorem Control.damped (c : Control S L P μ h) (l : Tendsto L atTop atTop)
    (r : Rates F d z μ) (p : 0 < τ)
    (u : ∀ᶠ n in atTop, α ≤ probe S L P μ h τ n) :
    ∃ B : ℝ, 0 < B ∧ Excites S L P μ h α B := by
  obtain ⟨C,q⟩ := c.envelope l r
  have a := (c.inputs l r).1 0 le_rfl
  refine ⟨max C 1*(2/τ^2),mul_pos (one_pos.trans_le (le_max_right _ _)) (by positivity),?_⟩
  filter_upwards [l.eventually (eventually_gt_atTop 0),a,q,u] with n b v j k
  have e := S.heat _ _ b b
  have id : pairTerms (P n) (states S L n) μ h (L n) 0 =
      entry (P n) (states S L n) μ h (L n) := by funext i; simp [pairTerms,term]
  rw [id] at v
  rw [corr,id] at j
  exact damped_moment (amp_nn (prob_nn e b)) (energy_nn e r.speed) p v
    (j.trans (le_max_left C 1)) k

theorem Control.detect (c : Control S L P μ h) (l : Tendsto L atTop atTop)
    (r : Rates F d z μ) (w : Plane S L P μ h g) (p : 0 < τ)
    (u : g (2*τ) < g τ) : Persists S L P μ h τ := by
  let a := (g τ - g (2*τ))/(2*τ)
  have v := c.transfer l r w
  have e : ∀ᶠ n in atTop, ∀ i, 0 ≤ shifted (states S L n) μ i :=
    (l.eventually (eventually_gt_atTop 0)).mono fun n q =>
      energy_nn (S.heat _ _ q q) r.speed
  have i := (v.frozen_limit e p.le).sub (v.frozen_limit e (show 0 ≤ 2*τ by positivity))
  have j : τ*a < g τ - g (2*τ) := by
    rw [show τ*a = (g τ-g (2*τ))/2 by unfold a; field_simp]
    linarith
  refine ⟨a,div_pos (sub_pos.mpr u) (by positivity),?_⟩
  filter_upwards [i.eventually (lt_mem_nhds j),e,v.nn,v.series 0 le_rfl] with n k a b f
  rw [show term (entry (P n) (states S L n) μ h (L n)) (shifted (states S L n) μ) 0 =
      entry (P n) (states S L n) μ h (L n) by funext i; simp [term]] at f
  exact le_of_mul_le_mul_left (k.le.trans (test_lower b a p f.summable)) p

lemma Laplace.strict {ρ : Measure ℝ} [IsFiniteMeasure ρ] (w : Laplace ρ g)
    (p : 0 < τ) (u : 0 < ρ (Set.Ioi 0)) : g (2*τ) < g τ := by
  have a := w.finite p.le
  have q : 0 ≤ 2*τ := by positivity
  have b := w.finite q
  rw [← sub_pos,w.rep _ p.le,w.rep _ q,← integral_sub a b]
  have j : Integrable (fun x => exp (-τ*x)-exp (-(2*τ)*x)) ρ := a.sub b
  have e : 0 ≤ᵐ[ρ] (fun x => exp (-τ*x)-exp (-(2*τ)*x)) := by
    filter_upwards [w.positive] with x k
    exact sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
  refine (integral_pos_iff_support_of_nonneg_ae e j).mpr (u.trans_le (measure_mono ?_))
  intro x hx
  exact (sub_pos.mpr (exp_lt_exp.mpr
    (show -(2*τ)*x < -τ*x by nlinarith only [mul_pos p (show 0 < x from hx)]))).ne'

end Strip

end Exterior
end YMCS.Five
end
