import WilsonSpaceTailPlane
/-!
# Equicontinuity for spatial averages of physical loss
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


include u

theorem local_moves (p : ℕ) (t : Date) (h : Near (span N) atTop x t.val)
    (f : Bump) (ε : ℝ) (e : 0 < ε) :
    ∃ V ∈ 𝓝 (0:Area), ∀ᶠ i in atTop, ∀ v : Plane.Base (N i), chart _ v ∈ V →
      f.error (anchorField N b k L p x i) v ≤ f.error (anchorField N b k L p x i) 0 + ε := by
  let M := modulus θ (pad t.val)+1
  have a : Continuous (fun y => shifted y f.window) :=
    shifted_continuous.comp (continuous_id.prodMk (continuous_const (y:=f.window)))
  have c : Continuous (fun y => dist f.window (shifted y f.window) * M) :=
    (continuous_const.dist a).mul continuous_const
  have l : ∀ᶠ y in 𝓝 (0:Area), dist f.window (shifted y f.window) * M < ε :=
    c.continuousAt.eventually (gt_mem_nhds (by simpa [shifted_zero] using e))
  refine ⟨_,l,?_⟩
  filter_upwards [u.tests.amount p p h t.2] with i d
  intro v b
  have j := perturb_half f.window (shifted (chart _ v) f.window) p p i (x i) d
  rw [← half_move,dist_eq_norm] at j
  have g := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (j.trans (le_of_lt b)))
  rw [Complex.sub_re] at g
  rw [anchor_error,anchor_error]
  linarith only [g]

#print axioms local_moves
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
