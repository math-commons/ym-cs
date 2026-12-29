import WilsonSpaceSplitHolomorphic
/-!
# All-lag criteria for retention and escape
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


include u r w z m

theorem sharp_retention (lt : θ < 1) (p : ℕ) (t : Date) :
    regular N b k (fun i => L i p) θ ↔ residual u r w z p t = 0 := by
  rw [sharp_iff (u.tests p) lt]
  let s : Date := ⟨1/2,by norm_num⟩
  have v := defect_iff u r m w z p s ((u.tests p).prices.samples s.val)
  exact v.trans ⟨residual_vanish u r w z p s t,residual_vanish u r w z p t s⟩

theorem tight_all_lags (lt : θ < 1) (p : ℕ) (t : Date) (h : Near (span N) atTop x t.val) :
    regular N b k (fun i => L i p) θ ↔ spatialTight N (anchorField N b k L p x) :=
  (sharp_retention u r m w z lt p t).trans (defect_iff u r m w z p t h).symm

theorem retained_zero (p : ℕ) (t : Date) :
    retained u r w z p t = 0 ↔ ∀ f : Window, probes u r (p,f,t) = 0 := by
  constructor
  · intro e f
    simp only [point_identity u r m w z p t f,e,map_zero,smul_zero,integral_zero]
  intro h
  by_contra g
  let a := retained u r w z p t
  have d : spread u r m a 0 0 < 0 := by
    rw [spread,neg_zero,group_zero,← RCLike.re_to_complex,inner_self_eq_norm_sq]
    have j : 0 < ‖a‖ := norm_pos_iff.mpr g
    exact sub_neg.mpr (sq_pos_of_pos j)
  obtain ⟨f,o,l⟩ := Bump.cost_low (spread_cont u r m a 0) (show spread u r m a 0 0 < spread u r m a 0 0/2 by linarith)
  rw [spread_pair,← point_identity,h,inner_zero_left,Complex.zero_re,mul_zero,sub_zero] at l
  exact (mul_neg_of_pos_of_neg o (div_neg_of_neg_of_pos d (by norm_num))).not_ge l

#print axioms sharp_retention
#print axioms tight_all_lags
#print axioms retained_zero
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
