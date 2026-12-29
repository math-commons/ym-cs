import WilsonSpaceLossProbe
/-!
# No bounded band captures more than the norm of the projected vector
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Point → E} (r : Represents (shelf R) u.positive u.time φ)

variable [CompleteSpace E]

variable (m : RefinesSpace N)

variable (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {ψ : Point → D} {g : JointPositive W} {c : ∀ p q, ContinuousOn (W p q) (Set.Ioo 0 1)}
    (z : Represents W g c ψ)

variable {n : ℕ} {a₀ c₀ : Date}


lemma allowance (A : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ A < (1-δ)^2*(A+ε) := by
  have c : Continuous (fun d : ℝ => (1-d)^2*(A+ε)) := by fun_prop
  have l : ∀ᶠ d in 𝓝 (0:ℝ), A < (1-d)^2*(A+ε) :=
    c.continuousAt.eventually (lt_mem_nhds (by simpa using lt_add_of_pos_right A e))
  exact ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds ((gt_mem_nhds zero_lt_one).and l) :
      ∀ᶠ d in 𝓝[>] (0:ℝ), d < 1 ∧ A < (1-d)^2*(A+ε))).exists

include u r m w z

theorem retained_cap (p : ℕ) (t : Date) (h : Near (span N) atTop x t.val)
    {T ε : ℝ} (d : 0 < T) (e : 0 < ε) :
    ∀ᶠ i in atTop, below (anchorField N b k L p x i) T ≤ ‖retained u r w z p t‖^2 + ε := by
  let a := ‖retained u r w z p t‖
  obtain ⟨δ,j,k₀,l⟩ := allowance (a^2) e
  obtain ⟨f,b₀,c₀⟩ := Bump.low d j
  have c₁ : ‖probes u r (p,f.window,t)‖^2 < (f.mass * (1-δ))^2*(a^2+ε) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (retained_bound u r m w z p t f) 2).trans_lt ?_
    rw [mul_pow,mul_pow, mul_assoc]
    exact mul_lt_mul_of_pos_left l (by positivity)
  have v := (f.mass_limit m).mul_const (1-δ)
  have o := mul_pos b₀ (sub_pos.mpr k₀)
  have P := (physical_view u r m w z p t h).bound
  filter_upwards [P.pos,v.eventually (lt_mem_nhds o),
    (response_limit u r p t h f).eventually_lt ((v.pow 2).mul_const (a^2+ε)) c₁]
    with i g n t'
  exact le_of_mul_le_mul_left ((f.response_lower g k₀.le (c₀ (N i))).trans t'.le)
    (sq_pos_of_pos n)

#print axioms allowance
#print axioms retained_cap
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
