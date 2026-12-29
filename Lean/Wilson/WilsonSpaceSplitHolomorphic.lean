import WilsonSpaceSplitProjection
/-!
# Any interior zero propagates through the full thermal strip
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


lemma tends_orbit (a : ℂ) : Tendsto (fun t : ℝ => a+t*Complex.I) (𝓝[≠] 0) (𝓝[≠] a) := by
  rw [tendsto_nhdsWithin_iff]
  have j : Continuous (fun t : ℝ => a+t*Complex.I) := by fun_prop
  refine ⟨?_,?_⟩
  · simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
      (j.continuousWithinAt (x:=0) (s:={0}ᶜ)).tendsto
  filter_upwards [self_mem_nhdsWithin] with t h
  simpa [Complex.I_ne_zero] using h

include z

theorem drop_label {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (A : D →L[ℂ] B) (j : ∀ t : ℝ, ∀ y, A y = 0 → A (z.evolution t y) = 0)
    {p : ℕ} {a : ℂ} (h : a ∈ zone) (e : A (state ψ p a) = 0) :
    ∀ c ∈ zone, A (state ψ p c) = 0 := by
  intro b u₀
  have l : AnalyticOnNhd ℂ (fun c => A (state ψ p c)) zone := by
    intro c v
    exact (A.analyticAt _).comp (z.analytic p c v)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq l
    (analyticOnNhd_const (v:=(0:B))) zone_connected h ?_ u₀
  apply (tends_orbit a).frequently
  apply Eventually.frequently
  filter_upwards with t
  rw [← z.evolve_state _ h]
  exact j t _ e

include u r w

theorem residual_vanish (p : ℕ) (s t : Date) (e : residual u r w z p s = 0) :
    residual u r w z p t = 0 :=
  drop_label z (remainder u r w z) (by
    intro v y h
    rw [remainder_time,h,map_zero]) (p:=2*p) (position_zone s.2) e _ (position_zone t.2)

theorem retained_vanish (p : ℕ) (s t : Date) (e : retained u r w z p s = 0) :
    retained u r w z p t = 0 :=
  drop_label z (project u r w z) (by
    intro v y h
    rw [project_time,h,map_zero]) (p:=2*p) (position_zone s.2) e _ (position_zone t.2)

#print axioms tends_orbit
#print axioms drop_label
#print axioms residual_vanish
#print axioms retained_vanish
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
