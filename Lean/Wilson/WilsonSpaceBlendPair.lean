import WilsonSpaceBlendApprox
/-!
# Uniform uncut spacetime convergence for arbitrary spatial weights
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}

variable (h : Palette N b k L F θ) {W : ℕ → ℕ → ℝ → ℂ}

variable (r : Records N b k L F W)
variable {i : ℕ} {s₀ : ℝ}


include h r

theorem Records.approx (p q : ℕ) (lt : θ < 1) :
    Approx both (fun x => budget θ x.1 * budget θ x.2)
      (twoDates N b k L F p q) (block W p q) := by
  refine ⟨(int_budget lt).mul_prod (int_budget lt),fun i =>
    (dates_measurable N b k L F p q i).aestronglyMeasurable,?_,?_⟩
  · filter_upwards [h.corner p q] with i e
    filter_upwards [both_ae] with x hx
    rcases x with ⟨s,t⟩
    have a := e s hx.1 t hx.2
    have z := e t hx.2 s hx.1
    rw [show twoDates N b k L F p q i (t,s) = twoDates N b k L F p q i (s,t) by
      simp only [twoDates,gap,add_comm]] at z
    rw [sq]
    exact mul_le_mul a z (norm_nonneg _) ((norm_nonneg _).trans a)
  exact both_ae.mono (fun _ z => r.tends_dates h p q z.1 z.2)

theorem Records.pair_uniform (p q : ℕ) (lt : θ < 1) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f j : Lp ℂ 2 clock,
      ‖reading (twoDates N b k L F p q i) f j - reading (block W p q) f j‖ ≤
        ‖f‖ * ‖j‖ * ε := by
  have a := r.approx h p q lt
  have l : Real.sqrt 0 < ε := by rwa [Real.sqrt_zero]
  filter_upwards [a.eventual,a.strong.sqrt.eventually (gt_mem_nhds l)] with i v z
  intro f j
  have s := reading_error (Lp.memLp f) (Lp.memLp j) v a.mem
  rw [Lp.norm_toLp,Lp.norm_toLp] at s
  exact s.trans (mul_le_mul_of_nonneg_left (le_of_lt z) (by positivity))

#print axioms Records.approx
#print axioms Records.pair_uniform
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
