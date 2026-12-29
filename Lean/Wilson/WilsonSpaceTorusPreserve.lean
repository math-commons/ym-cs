import WilsonSpaceTorusGram
/-!
# Spatial translations act by isometries on the entire thermal Hilbert space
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


def drift (v : Area) (z : Probe) : Probe :=
  (z.1,shifted v z.2.1,z.2.2)

lemma drift_zero (z : Probe) : drift 0 z = z := by simp [drift]

lemma drift_add (v w : Area) (z : Probe) : drift (v+w) z = drift v (drift w z) := by
  simp [drift,shifted_add]

include r m

theorem preserve (v : Area) :
    ∃ A : E →ₗᵢ[ℂ] E, ∀ x, A (probes u r x) = probes u r (drift v x) := by
  refine Time.Mixed.embed (v:=probes u r) (w:=probes u r ∘ drift v) (probes_total u r) ?_
  rintro ⟨p,f,s⟩ ⟨q,g,t⟩
  have w : (s.val+t.val)/2 ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by linarith [s.2.1,t.2.1],by linarith [s.2.2,t.2.2]⟩
  simp only [Function.comp_apply,drift,probe_inner,u.invariant m _ _ _ _ _ w]

def action (m : RefinesSpace N) (v : Area) : E →ₗᵢ[ℂ] E :=
  (preserve u r m v).choose

theorem action_probe (v : Area) (x : Probe) :
    action u r m v (probes u r x) = probes u r (drift v x) :=
  (preserve u r m v).choose_spec x

#print axioms drift_zero
#print axioms drift_add
#print axioms preserve
#print axioms action_probe
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
