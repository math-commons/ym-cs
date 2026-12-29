import FacetLayers
import FacetPhase
/-!
# Arbitrary simultaneous face insertions and spatial histories are contractions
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
variable {β M : ℝ} {k : ℤ} {a : ℝ → ℝ}

lemma coarse (ha : Continuous a) (s l : Pattern N) (F : Tests N) (L : List (Layer N i)) :
    F.withLayers β k a s l L ≤ ∫ U, ‖determinant k U * (weighted β true a s U:ℂ)‖ ∂prior N := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have z := ((determinant_continuous k).mul (Complex.continuous_ofReal.comp
    (w_cont β true ha s))).norm
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (z.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ fun U => ?_)
  dsimp only [body]
  rw [← mul_assoc,← mul_assoc,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Layer.norm_le L U)).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm l U)

theorem strip (d : EvenBox N) (ha : Continuous a) (lo : ∀ x, 0 ≤ a x)
    (z : ∀ s : Pattern N, score β k true a s ≤ M)
    (F : Tests N) (s l : Pattern N) (L : List (Layer N i)) :
    F.withLayers β k a s l L ≤ M := by
  let X := (Tests N × Pattern N × Pattern N) × List (Layer N i)
  let q := fun x : X => x.1.1.withLayers β k a x.1.2.1 x.1.2.2 x.2
  let g := fun t : Pattern N => ∫ U, ‖determinant k U * (weighted β true a t U:ℂ)‖ ∂prior N
  obtain ⟨b,_,p⟩ := univ.exists_max_image g univ_nonempty
  refine Layer.remove (fun x : X => x.2.length) q (M:=g b) ?_ ?_ ?_ ((F,s,l),L)
  · rintro ⟨⟨F,s,l⟩,L⟩
    exact (coarse ha s l F L).trans (p s (mem_univ _))
  · rintro ⟨⟨F,s,l⟩,L⟩ t
    have u : L = [] := List.length_eq_zero_iff.mp t
    subst L
    simpa [q,withLayers,value] using remove d ha lo z F s l
  · rintro ⟨⟨F,s,l⟩,L⟩ t
    cases L with
    | nil => exact (Nat.lt_irrefl _ t).elim
    | cons H L =>
      obtain ⟨n,e⟩ := d i
      let c : Cut N := ⟨i,H.atSite i,n,e⟩
      have b : c.wall false H.atSite := by
        refine ⟨rfl,Or.inl ?_⟩
        simp [Cut.height,Cut.coord,c]
      obtain ⟨A,P,Q,v,h⟩ := c.split_strict H L b
      refine ⟨((F.both c,c.copy true false s,c.copy true true l),c.both P),
        (((F.flip c).both c,c.copy true false (s ∘ c.reflectMark true),
          c.copy true true (l ∘ c.reflectMark true)),c.both Q),
        F.compare_layers c β k s l ha lo v,?_⟩
      change (c.both P).length + (c.both Q).length + 2 ≤ 2*(H::L).length
      rw [c.length_both,c.length_both,List.length_cons]
      omega

theorem history (d : EvenBox N) (β : ℝ) (k : ℤ) (F : Tests N) (L : List (Layer N i)) :
    ‖expectation β k (fun U => Layer.eval L U * F.full U)‖ ≤ 1 := by
  have b : ∀ s : Pattern N, score β k true (fun _ => 1) s ≤ ‖Z N β k‖ := by
    intro s
    unfold score amplitude Z
    exact le_of_eq (congrArg Norm.norm (integral_congr_ae (ae_of_all _ fun U => by
      simp [weighted,product,atMark,density,mul_comm])))
  rw [expectation,norm_div]
  refine div_le_one_of_le₀ (le_trans (le_of_eq ?_) (strip d continuous_const
    (fun _ => zero_le_one) b F (fun _ => false) (fun _ => true) L)) (norm_nonneg _)
  rw [withLayers,integralC]
  exact congrArg Norm.norm (integral_congr_ae (ae_of_all _ fun U => by
    simp [body,full_eval,weighted,product,atMark,density,mul_assoc,mul_left_comm,mul_comm]))

#print axioms coarse
#print axioms strip
#print axioms history
end Tests
end Facet
end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
