import WilsonSpaceTorusPeriod
/-!
# The dense stock of real thermal packet states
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


def shelf (R : Responses) : ℕ → ℕ → ℝ → ℂ :=
  changeTests R (fun i => (Nat.unpair i).1) (fun i => windows (Nat.unpair i).2)

theorem shelf_label (R : Responses) (p q i j : ℕ) :
    shelf R (Nat.pair p i) (Nat.pair q j) = R p q (windows i) (windows j) := by
  simp [shelf,changeTests]

include u

theorem TorusLimit.positive : JointPositive (shelf R) := by
  obtain ⟨d,e⟩ := u.restrict (fun i => (Nat.unpair i).1) (fun i => windows (Nat.unpair i).2)
  exact e.centered d

theorem TorusLimit.time : ∀ p q, ContinuousOn (shelf R p q) (Set.Ioo 0 1) :=
  fun _ _ => u.continuous _ _ _ _

theorem TorusLimit.susceptibility (lt : θ < 1) :
    ∀ p q, IntegrableOn (shelf R p q) (Set.Ioo 0 1) := by
  obtain ⟨d,e⟩ := u.restrict (fun i => (Nat.unpair i).1) (fun i => windows (Nat.unpair i).2)
  exact fun p q => e.integrable d p q lt

theorem TorusLimit.space :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E),
      CompleteSpace E ∧ ∃ φ : Point → E, Represents (shelf R) u.positive u.time φ :=
  hilbert u.positive u.time

#print axioms shelf_label
#print axioms TorusLimit.positive
#print axioms TorusLimit.time
#print axioms TorusLimit.susceptibility
#print axioms TorusLimit.space
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
