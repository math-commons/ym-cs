import WilsonSpaceLossCapture
/-!
# Exact escaped and retained masses for the uncut physically normalized pair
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


include r m w z

theorem escaped_mass (p : ℕ) (t : Date) (h : Near (span N) atTop x t.val)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ T in atTop, ∀ᶠ i in atTop,
      |beyond (anchorField N b k L p x i) T - ‖residual u r w z p t‖^2| ≤ ε ∧
      |below (anchorField N b k L p x i) T - ‖retained u r w z p t‖^2| ≤ ε := by
  have a := physical_view u r m w z p t h
  obtain ⟨S,o,l⟩ := a.upper (by rw [spread_origin]; exact sq_nonneg _) (half_pos e)
  have j := (point_power w p t h).eventually
    (lt_mem_nhds (sub_lt_self ((W (2*p) (2*p) t.val).re-1) (half_pos e)))
  rw [← budget_split u r w z p t] at j
  filter_upwards [eventually_ge_atTop S] with T d
  filter_upwards [a.bound.pos,j,l T d,retained_cap u r m w z p t h (o.trans_le d) (half_pos e)]
    with i u₀ m₀ v₀ n
  have q := partition_mass u₀ T
  rw [spread_origin] at v₀
  exact ⟨abs_le.mpr ⟨by linarith only [q,m₀,n],by linarith only [v₀,e]⟩,
    abs_le.mpr ⟨by linarith only [q,m₀,v₀],by linarith only [n,e]⟩⟩

#print axioms escaped_mass
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
