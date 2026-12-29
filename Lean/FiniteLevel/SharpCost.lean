import SharpPatch
/-!
# The uncut spatial condition is area squared divided by the coupling
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open Torus.WilsonLoop Torus.WilsonLoop.Time MomentCap Mirror
open LatticePaths Torus.Vacuum Bridge Torus.WilsonLoop.Average
open scoped Matrix.Norms.L2Operator
namespace Detour
variable {β r d δ : ℝ} {k : ℤ} {e : Place N}

variable {t : Stamp N} {L : List (Layer N 2)}

namespace Sharp
open LocalDet Vacuum.Forest
variable {c D : ℝ} {A B : Layer N i}

variable {I : Type} {W : I → Shape} {b : I → ℝ} {f : Filter I} {n : I → ℕ}

def Small (b : I → ℝ) (f : Filter I) (n : I → ℕ) :=
  Tendsto (fun j => (n j:ℝ)^2 / b j) f (𝓝 0)

def Room (W : I → Shape) (b : I → ℝ) (f : Filter I) :=
  ∀ᶠ j in f, log (b j) ≤ BulkFree.volume (W j)

lemma rate_small (u : Small b f n) (c : ℝ) :
    Tendsto (fun j => n j * rate (b j) c) f (𝓝 0) := by
  unfold Small at u
  have t := ((u.const_mul (2:ℝ)).sqrt).mul_const (exp c)
  rw [mul_zero,Real.sqrt_zero,zero_mul] at t
  refine t.congr fun j => ?_
  rw [show 2*((n j:ℝ)^2/b j) = (n j:ℝ)^2 * (2/b j) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),mul_assoc]
  rfl

theorem small (g : Tendsto b f atTop) (z : ∀ᶠ j in f, EvenBox (W j))
    (v : Room W b f) (k : ℤ) (a : Small b f n) (R : I → ℂ)
    (e : ∀ᶠ j in f, ∀ D, Prices 1 D → EvenBox (W j) → 4 ≤ b j →
      Funded (W j) (b j) k D (fee k D) → ‖R j‖ ≤ n j * rate (b j) (fee k D)) :
    Tendsto R f (𝓝 0) := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ) < 1)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (rate_small a (fee k D))
  filter_upwards [z,v,e,g.eventually (eventually_ge_atTop 4)] with j o h y l
  exact y D p o l (fund p k h)

#print axioms rate_small
#print axioms small

end Sharp
end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
