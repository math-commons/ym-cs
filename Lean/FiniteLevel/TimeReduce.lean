import TimeAuxiliary
/-!
# Exact one-axis decimation in the compact signed theory
The identity applies to continuous gauge-invariant densities.
The conditional integral may be complex and may vanish.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace Decimation
open MeasureTheory
variable {M : Shape}

def reduced (g : Torus.Field (twice M) → ℂ) (Q : Torus.Field M) : ℂ :=
  ∫ V, g (expand Q V) ∂law M

def Invariant (g : Torus.Field M → ℂ) : Prop :=
  ∀ (a : Frames M) (U : Torus.Field M), g (rotate a U) = g U

variable {g : Torus.Field (twice M) → ℂ}

lemma integrate_frame (v : Invariant g) (c : Continuous g) (Q : Torus.Field M) :
    (∫ V, g (unpack (Q,V)) ∂prior M) = reduced g Q := by
  have h : Integrable (fun W => g (expand Q W)) (law M) :=
    (c.comp (expanded_cont Q)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [reduced,← Momentum.rearranged (forget_law M) h]
  apply integral_congr_ae
  refine ae_of_all _ fun V => ?_
  dsimp only
  rw [expand_forget,← eliminate,v _ _]

lemma reduced_int (v : Invariant g) (c : Continuous g) :
    Integrable (reduced g) (prior M) := by
  have a : Integrable (fun p => g (unpack p)) ((prior M).prod (prior M)) :=
    (c.comp (unpack_cont M)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have e : reduced g = (fun Q => ∫ V, g (unpack (Q,V)) ∂prior M) :=
    funext fun Q => (integrate_frame v c Q).symm
  rw [e]
  exact a.integral_prod_left

theorem integrate (v : Invariant g) (c : Continuous g) :
    (∫ U, g U ∂prior (twice M)) = ∫ Q, reduced g Q ∂prior M := by
  have a : Integrable (fun p => g (unpack p)) ((prior M).prod (prior M)) :=
    (c.comp (unpack_cont M)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have t : Integrable g (prior (twice M)) :=
    c.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← Momentum.rearranged (unpack_law M) t, integral_prod _ a]
  exact integral_congr_ae (ae_of_all _ (integrate_frame v c))

def effective (β : ℝ) (k : ℤ) (Q : Torus.Field M) := reduced (density β k) Q

theorem actual (M : Shape) (β : ℝ) (k : ℤ) :
    Z (twice M) β k = ∫ Q, effective β k Q ∂prior M :=
  integrate (fun a U => density_rotated a U _ _) (density_continuous β k)

end Decimation

#print axioms Decimation.integrate_frame
#print axioms Decimation.reduced_int
#print axioms Decimation.integrate
#print axioms Decimation.actual

end FiveBox
end YMCS.Marked.FiniteLevel
