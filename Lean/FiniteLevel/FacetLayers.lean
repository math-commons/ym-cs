import FacetCore
import ScreenBound
/-!
# Reflection bound with both face insertions and parallel slice tests
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Facet

namespace Tests
variable (F : Tests N) (c : Cut N) (β : ℝ) (k : ℤ) {a : ℝ → ℝ} (s l : Pattern N)

def withLayers (β : ℝ) (k : ℤ) (a : ℝ → ℝ) (s l : Pattern N) (L : List (Layer N i)) :=
  ‖integralC k (fun U => F.body β a s l U * Layer.eval L U)‖

theorem compare_layers (ha : Continuous a) (lo : ∀ x, 0 ≤ a x)
    {L A P Q : List (Layer N c.axis)} (v : c.splitLayers L A P Q) :
    2 * F.withLayers β k a s l L ≤
      (F.both c).withLayers β k a (c.copy true false s) (c.copy true true l) (c.both P) +
      ((F.flip c).both c).withLayers β k a (c.copy true false (s ∘ c.reflectMark true))
        (c.copy true true (l ∘ c.reflectMark true)) (c.both Q) := by
  obtain ⟨p,q,_,y⟩ := v
  refine c.comparisonC k
    ((F.body_cont β s l ha).mul (Layer.continuous L))
    ((body_cont _ _ _ _ ha).mul (Layer.continuous (c.both P)))
    ((body_cont _ _ _ _ ha).mul (Layer.continuous (c.both Q))) fun B => ?_
  have e : 0 ≤ c.seamWeight β B :=
    c.boundary_nn _ (fun _ => (Real.exp_pos _).le) _ _
  have h := mul_nonneg e (c.boundary_nn true lo s B)
  refine ⟨fun U => F.state c β a s l B U * Layer.eval P U,
    fun U => (F.flip c).state c β a (s ∘ c.reflectMark true) (l ∘ c.reflectMark true) B U * Layer.eval Q U,
    ↑(c.seamWeight β B * c.boundary true a s B) * (F.rim c l B * Layer.eval A B),
    c.seamWeight β B * c.boundary true a s B,
    (state_cont _ _ _ _ _ ha _).mul (Layer.continuous P),
    (state_cont _ _ _ _ _ ha _).mul (Layer.continuous Q),?_,?_,?_,?_⟩
  · rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
    exact mul_le_of_le_one_right h (mul_le_one₀ (F.rim_norm c l B) (norm_nonneg _) (Layer.norm_le A B))
  · intro U V
    simp only [body_split,y,map_mul]
    ring
  · intro U V
    simp only [body_dual,c.both_eval p,map_mul]
    ring
  · intro U V
    simp only [body_dual,c.both_eval q,c.b_flip,map_mul]
    ring

#print axioms compare_layers
end Tests
end Facet
end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
