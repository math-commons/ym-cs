import ScreenInequality
import ScreenDrift
/-!
# Eliminating all bounded parallel layers while retaining the enhanced plaquette marks
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Layer
variable {β M : ℝ} {k : ℤ} {a : ℝ → ℝ} {F : Sources N}

lemma crude (ha : Continuous a) (s : Pattern N) (l : Labels N) (L : List (Layer N i)) :
    reading β k a F s l L ≤ ∫ U, ‖determinant k U * observed β a F s l U‖ ∂prior N := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have z := ((determinant_continuous k).mul (observed_cont β F ha s l)).norm
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (z.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ fun U => ?_)
  dsimp only
  rw [← mul_assoc,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_le L U)

theorem strip (d : EvenBox N) (ha : Continuous a) (lo : ∀ x, 0 ≤ a x)
    (z : ∀ s : Pattern N, score β k true a s ≤ M) (s : Pattern N) (l : Labels N)
    (L : List (Layer N i)) : reading β k a F s l L ≤ M := by
  let X := Colored N × List (Layer N i)
  let q := fun x : X => reading β k a F x.1.1 x.1.2 x.2
  let g := fun x : Colored N => ∫ U, ‖determinant k U * observed β a F x.1 x.2 U‖ ∂prior N
  obtain ⟨b,_,p⟩ := univ.exists_max_image g univ_nonempty
  refine remove (fun x : X => x.2.length) q (M:=g b) ?_ ?_ ?_ ((s,l),L)
  · rintro ⟨⟨s,l⟩,L⟩
    exact (crude ha s l L).trans (p (s,l) (mem_univ _))
  · rintro ⟨⟨s,l⟩,L⟩ t
    have u : L = [] := List.length_eq_zero_iff.mp t
    subst L
    obtain ⟨v,h⟩ := eliminate d β k F ha lo s l
    exact (reading_nil β k a F s l (i:=i)).le.trans (h.trans (z v))
  · rintro ⟨⟨s,l⟩,L⟩ t
    cases L with
    | nil => exact (Nat.lt_irrefl _ t).elim
    | cons H L =>
      obtain ⟨n,e⟩ := d i
      let c : Cut N := ⟨i,H.atSite i,n,e⟩
      have b : c.wall false H.atSite := by
        refine ⟨rfl,Or.inl ?_⟩
        simp [Cut.height,Cut.coord,c]
      obtain ⟨A,P,Q,v,h⟩ := c.split_strict H L b
      refine ⟨((c.copy true false s,c.duplicate l),c.both P),
        ((c.copy true false (s ∘ c.reflectMark true), c.duplicate (c.flipLabels l)),c.both Q),
        c.signed_layers β k F ha lo s l v,?_⟩
      change (c.both P).length + (c.both Q).length + 2 ≤ 2*(H::L).length
      rw [c.length_both,c.length_both,List.length_cons]
      omega

#print axioms crude
#print axioms strip
end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
