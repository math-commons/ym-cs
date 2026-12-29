import WilsonSpaceTorusPreserve
/-!
# A unitary representation of the full spatial torus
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


include u r

theorem probe_ext {A B : E →ₗᵢ[ℂ] E} (p : ∀ x, A (probes u r x) = B (probes u r x)) :
    A = B := by
  have e : ⇑A = ⇑B := by
    apply Continuous.ext_on (probes_total u r) A.continuous B.continuous
    intro y h
    change y ∈ Submodule.span ℂ (Set.range (probes u r)) at h
    induction h using Submodule.span_induction with
    | mem y h => obtain ⟨x,rfl⟩ := h; exact p x
    | zero => simp
    | add _ _ _ _ e f => rw [map_add,map_add,e,f]
    | smul _ _ _ h => rw [map_smul,map_smul,h]
  exact DFunLike.coe_injective e

include m

theorem action_zero : action u r m 0 = LinearIsometry.id (R:=ℂ) := by
  refine probe_ext u r (fun x => ?_)
  rw [action_probe,drift_zero]
  rfl

theorem action_add (v w : Area) :
    action u r m (v+w) = (action u r m v).comp (action u r m w) := by
  refine probe_ext u r (fun x => ?_)
  change _ = action u r m v (action u r m w (probes u r x))
  rw [action_probe,action_probe,action_probe,drift_add]

theorem action_return (v : Area) (x : E) : action u r m v (action u r m (-v) x) = x := by
  change (action u r m v).comp (action u r m (-v)) x = x
  rw [← action_add,add_neg_cancel,action_zero]
  rfl

def translation (m : RefinesSpace N) (v : Area) : E ≃ₗᵢ[ℂ] E :=
  LinearIsometryEquiv.ofSurjective (action u r m v)
    (fun y => ⟨action u r m (-v) y,action_return u r m v y⟩)

theorem translate (v : Area) (p : ℕ) (f : Window) (s : Date) :
    translation u r m v (probes u r (p,f,s)) = probes u r (p,shifted v f,s) :=
  action_probe u r m v _

theorem group_add (v w : Area) (x : E) :
    translation u r m (v+w) x = translation u r m v (translation u r m w x) :=
  DFunLike.congr_fun (action_add u r m v w) x

theorem group_zero (x : E) : translation u r m 0 x = x :=
  DFunLike.congr_fun (action_zero u r m) x

#print axioms probe_ext
#print axioms action_add
#print axioms translate
#print axioms group_add
#print axioms group_zero
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
