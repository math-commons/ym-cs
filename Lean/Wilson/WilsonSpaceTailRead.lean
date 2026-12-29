import WilsonSpaceTailOrbit
/-!
# Every interior observation gives a physical view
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


include w in
theorem point_power (p : ℕ) (t : Date) (h : Near (span N) atTop x t.val) :
    Tendsto (fun i => (anchorField N b k L p x i 0).re) atTop
      (𝓝 ((W (2*p) (2*p) t.val).re - 1)) := by
  have l := (w (2*p) (2*p) _ t.2 _ h).sub_const 1
  simp_rw [anchor_origin] at l
  exact Complex.continuous_re.continuousAt.tendsto.comp l

include u r m w z

theorem physical_view (p : ℕ) (t : Date) (h : Near (span N) atTop x t.val) :
    View N (anchorField N b k L p x)
      (spread u r m (retained u r w z p t) ((W (2*p) (2*p) t.val).re - 1)) := by
  refine ⟨plane_bounded (u.tests p) t.2 h,m,spread_cont u r m _ _,?_,local_moves u p t h⟩
  intro f
  have a := anchor_limit u r w z p p t t (tendsto_const_nhds (x:=f.window))
    (x:=x) (by rw [show (t.val+t.val)/2=t.val by ring]; exact h)
  have d := ((f.mass_limit m).mul (point_power w p t h)).sub
    (Complex.continuous_re.continuousAt.tendsto.comp a)
  rw [spread_pair,← point_identity]
  exact d.congr fun i => (anchor_error _ _ _ _).symm

theorem defect_iff (p : ℕ) (t : Date) (h : Near (span N) atTop x t.val) :
    spatialTight N (anchorField N b k L p x) ↔ residual u r w z p t = 0 := by
  have e := (physical_view u r m w z p t h).tight_iff
    (by rw [spread_origin]; exact sq_nonneg _)
  rwa [spread_origin,sq_eq_zero_iff,norm_eq_zero] at e

#print axioms point_power
#print axioms physical_view
#print axioms defect_iff
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
