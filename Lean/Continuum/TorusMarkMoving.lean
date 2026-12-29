import TorusMarkUniformError
import TorusMarkScale
/-! Uniform control at all placements, on arbitrary moving boxes. The denominator and all centering terms stay unchanged. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}
open Real
variable {A B : ℝ}

def clipped (k : ℤ) (α A : ℝ) (n : ℕ) (r : Mesh 1) (f : Field r.sides → ℂ) :=
  trim (beta 1 r.a) k (threshold k α A n r) f

theorem moving_error (v : Tails k m α A) (u : 0 < α) (w : 0 ≤ A)
    (a : Tendsto (fun i => (r i).a) F (𝓝 0)) (h : L ∈ sizes)
    (t : Tendsto (fun i => lengths (r i)) F (𝓝 L)) :
    ∀ᶠ i in F, ∀ n : ℕ, ∀ (M : Shape), Tall 4 M → ∀ (p : Fin n → Label)
      (x : Fin n → Site (r i).sides) (y : Fin n → Site M),
      let f := array (r i).a k p x y
      ‖expectation (beta 1 (r i).a) k f - clipped k α A n (r i) f‖ ≤ (r i).a/4 := by
  filter_upwards [(large_beta a).eventually (uniform_error v u w),
    eventual_card a t,eventually_tall a h t m] with i b d l n M g p x y
  have e := b _ l d _ le_rfl n _ (array_cont _ k p x y)
    (array_bound (r i).pos k g p x y)
  simpa only [clipped,threshold,beta,mul_one,inv_div] using e

lemma vanishes {f : I → ℂ} (a : Tendsto (fun i => (r i).a) F (𝓝 0))
    (h : ∀ᶠ i in F, ‖f i‖ ≤ (r i).a/4) : Tendsto f F (𝓝 0) := by
  exact squeeze_zero_norm' h (by simpa using a.div_const 4)

end YMCS.Marked.Stencil
end
