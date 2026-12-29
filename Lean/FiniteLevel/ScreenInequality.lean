import ScreenDuplicate
/-!
# The signed reflection inequality with rough plaquettes, bounded link factors and slices
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Layer

def reading (β : ℝ) (k : ℤ) (a : ℝ → ℝ) (F : Sources N) (s : Pattern N)
    (l : Labels N) (L : List (Layer N i)) :=
  ‖integralC k (fun U => observed β a F s l U * Layer.eval L U)‖

lemma reading_nil (β : ℝ) (k : ℤ) (a : ℝ → ℝ) (F : Sources N) (s : Pattern N)
    (l : Labels N) : reading β k a F s l ([] : List (Layer N i)) = markScore β k a F s l := by
  simp [reading,markScore]

end Layer
namespace Cut
variable (c : Cut N)
open Layer

theorem signed_layers (β : ℝ) (k : ℤ) (F : Sources N) {a : ℝ → ℝ} (ha : Continuous a)
    (lo : ∀ x, 0 ≤ a x) (s : Pattern N) (l : Labels N)
    {L A P Q : List (Layer N c.axis)} (v : c.splitLayers L A P Q) :
    2 * reading β k a F s l L ≤
      reading β k a F (c.copy true false s) (c.duplicate l) (c.both P) +
      reading β k a F (c.copy true false (s ∘ c.reflectMark true))
        (c.duplicate (c.flipLabels l)) (c.both Q) := by
  obtain ⟨p,q,_,y⟩ := v
  refine c.comparisonC k
    ((observed_cont β F ha s l).mul (Layer.continuous L))
    ((observed_cont β F ha _ _).mul (Layer.continuous (c.both P)))
    ((observed_cont β F ha _ _).mul (Layer.continuous (c.both Q))) fun B => ?_
  have e : 0 ≤ c.seamWeight β B :=
    c.boundary_nn _ (fun _ => (Real.exp_pos _).le) _ _
  have h := mul_nonneg e (c.boundary_nn true lo s B)
  refine ⟨fun U => c.state β F a s l B U * Layer.eval P U,
    fun U => c.state β F a (s ∘ c.reflectMark true) (c.flipLabels l) B U * Layer.eval Q U,
    ↑(c.seamWeight β B * c.boundary true a s B) * (c.wallFactor F l B * Layer.eval A B),
    c.seamWeight β B * c.boundary true a s B,
    (c.state_cont _ _ ha _ _ _).mul (Layer.continuous P),
    (c.state_cont _ _ ha _ _ _).mul (Layer.continuous Q),?_,?_,?_,?_⟩
  · rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
    exact mul_le_of_le_one_right h (mul_le_one₀ (c.wall_norm F l B) (norm_nonneg _) (norm_le A B))
  · intro U V
    simp only [split_observed,y,map_mul]
    ring
  · intro U V
    simp only [duplicate_observed,c.both_eval p,map_mul]
    ring
  · intro U V
    simp only [duplicate_observed,c.both_eval q,b_flip,map_mul]
    ring

#print axioms Layer.reading_nil
#print axioms signed_layers
end Cut

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
