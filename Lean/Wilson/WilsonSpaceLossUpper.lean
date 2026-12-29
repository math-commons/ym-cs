import WilsonSpaceLossFinite
/-!
# The asymptotic escaped mass cannot exceed the defect at the origin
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


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {P : ∀ i, Plane.Base (N i) → ℂ} (v : BoundedPower P)


variable {H : Area → ℝ}

theorem View.upper (d : View N P H) (n : 0 ≤ H 0) {ε : ℝ} (e : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ R : ℝ, T ≤ R → ∀ᶠ i in atTop, beyond (P i) R ≤ H 0 + ε := by
  have h := add_pos_of_nonneg_of_pos n e
  obtain ⟨f,p,l⟩ := Bump.cost_low d.cont (lt_add_of_pos_right (H 0) (half_pos e))
  let η := f.mass * (ε/4) / (H 0+ε)
  have j : 0 < η := by unfold η; positivity
  have m : η * (H 0+ε) = f.mass * (ε/4) := div_mul_cancel₀ _ h.ne'
  have w : f.cost H < (f.mass-η)*(H 0+ε) := by
    linarith only [l,m,mul_pos p e]
  have o : 0 < f.mass-η := pos_of_mul_pos_left
    (by linarith only [m,mul_pos p e,mul_nonneg p.le n]) h.le
  obtain ⟨T,t,r⟩ := f.high j
  refine ⟨T,t,?_⟩
  intro R g
  have q := (f.mass_limit d.refines).sub_const η
  filter_upwards [d.bound.pos,q.eventually (lt_mem_nhds o),
    (d.measured f).eventually_lt (q.mul_const (H 0+ε)) w] with i a b c
  exact le_of_mul_le_mul_left ((f.error_tail a (T:=R) (ε:=η)
    (fun χ j => r _ χ (g.trans_lt j))).trans c.le) b

#print axioms View.upper
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
