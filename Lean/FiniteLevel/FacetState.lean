import FacetBoth
/-!
# Joint factorization of positive plaquette marks and complex face sources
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

def body (β : ℝ) (a : ℝ → ℝ) (s l : Pattern N) (U : Field N) :=
  (weighted β true a s U:ℂ)*F.eval l U

def state (β : ℝ) (a : ℝ → ℝ) (s l : Pattern N) (B U : Field N) :=
  (c.tile β true a s B U:ℂ)*F.part c l B U

def value (β : ℝ) (k : ℤ) (a : ℝ → ℝ) (s l : Pattern N) :=
  ‖integralC k (F.body β a s l)‖

lemma body_cont (ha : Continuous a) : Continuous (F.body β a s l) :=
  (Complex.continuous_ofReal.comp (w_cont β true ha s)).mul (F.continuous l)

lemma state_cont (ha : Continuous a) (B : Field N) : Continuous (F.state c β a s l B) :=
  (Complex.continuous_ofReal.comp (c.tile_cont β true ha s B)).mul (F.part_cont _ _ _)

lemma body_split (a : ℝ → ℝ) (B U V : Field N) :
    F.body β a s l (c.paste B U V) =
      ((c.seamWeight β B * c.boundary true a s B:ℝ):ℂ)*F.rim c l B *
      (F.state c β a s l B U *
        conj ((F.flip c).state c β a (s ∘ c.reflectMark true) (l ∘ c.reflectMark true) B V)) := by
  rw [body,c.split_full,F.factor]
  simp only [state,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

lemma body_dual (a : ℝ → ℝ) (B U V : Field N) :
    (F.both c).body β a (c.copy true false s) (c.copy true true l) (c.paste B U V) =
      ((c.seamWeight β B * c.boundary true a s B:ℝ):ℂ) *
      (F.state c β a s l B U * conj (F.state c β a s l B V)) := by
  rw [body,c.copied,F.duplicate]
  simp only [state,Bool.false_eq_true,↓reduceIte,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

theorem compare (ha : Continuous a) (lo : ∀ x, 0 ≤ a x) :
    2 * F.value β k a s l ≤
      (F.both c).value β k a (c.copy true false s) (c.copy true true l) +
      ((F.flip c).both c).value β k a (c.copy true false (s ∘ c.reflectMark true))
        (c.copy true true (l ∘ c.reflectMark true)) := by
  refine c.comparisonC k (F.body_cont β s l ha) (body_cont _ _ _ _ ha)
    (body_cont _ _ _ _ ha) fun B => ?_
  have e : 0 ≤ c.seamWeight β B :=
    c.boundary_nn _ (fun _ => (Real.exp_pos _).le) _ _
  have p := mul_nonneg e (c.boundary_nn true lo s B)
  refine ⟨F.state c β a s l B,
    (F.flip c).state c β a (s ∘ c.reflectMark true) (l ∘ c.reflectMark true) B,
    ((c.seamWeight β B * c.boundary true a s B:ℝ):ℂ)*F.rim c l B,
    c.seamWeight β B * c.boundary true a s B,state_cont _ _ _ _ _ ha _,
    state_cont _ _ _ _ _ ha _,?_,F.body_split c β s l a B,F.body_dual c β s l a B,?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
    exact mul_le_of_le_one_right p (F.rim_norm c l B)
  · intro U V
    rw [body_dual,c.b_flip]

#print axioms body_cont
#print axioms state_cont
#print axioms body_split
#print axioms body_dual
#print axioms compare
end Tests
end Facet
end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
