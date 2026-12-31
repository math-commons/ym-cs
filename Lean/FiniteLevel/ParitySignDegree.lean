import ParityMovingPart
import ParityQuadraticMean
/-!
# Pulling the second angular coefficient back to a real vector space
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Degrees YMCS.SeriesGradient
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def QuadPoly (f : E → ℝ) := Poly f ∧ QuadraticPart f

lemma QuadPoly.scale {f : E → ℝ} (a : QuadPoly f) (c : ℝ) :
    QuadPoly (fun x => c * f x) := by
  refine ⟨(Poly.const c).mul a.1,fun x y => ?_⟩
  linear_combination c * a.2 x y

lemma QuadPoly.sub {f g : E → ℝ} (a : QuadPoly f) (b : QuadPoly g) :
    QuadPoly (fun x => f x - g x) := by
  refine ⟨a.1.sub b.1,fun x y => ?_⟩
  linear_combination a.2 x y - b.2 x y

lemma QuadPoly.pull {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → ℝ} (a : QuadPoly f) (L : G →L[ℝ] E) : QuadPoly (fun x => f (L x)) := by
  refine ⟨a.1.pull L,fun x y => ?_⟩
  simp only [map_add,map_sub,map_zero]
  exact a.2 _ _

lemma QuadPoly.sum (s : Finset J) (g : J → E → ℝ) (a : ∀ j, QuadPoly (g j)) :
    QuadPoly (fun x => ∑ j ∈ s, g j x) := by
  refine ⟨Poly.sum s g (fun j _ => (a j).1),fun x y => ?_⟩
  rw [← sum_add_distrib,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (a i).2 _ _

variable (F : Series J) (L : J → E →L[ℝ] ℝ)

lemma QuadPoly.monomial (m : J →₀ ℕ) :
    QuadPoly (fun x => (SeriesGradient.term (degreePart 2 F) m (fun i => L i x)).re) := by
  by_cases h : deg m = 2
  · obtain ⟨i,j,n,w⟩ := card_eq_two.mp h
    have e (x : E) : (SeriesGradient.term (degreePart 2 F) m (fun i => L i x)).re =
        (entry m (degreePart 2 F)).re * (L i.1 x * L j.1 x) := by
      simp [SeriesGradient.term,w,prod_insert,n,Complex.mul_re]
    simp_rw [e]
    refine QuadPoly.scale ⟨(Poly.lin _).mul (Poly.lin _),fun x y => ?_⟩ _
    simp only [map_add,map_sub,map_zero]
    ring
  simp only [SeriesGradient.term,degreePart,select_entry,if_neg h,zero_mul,Complex.zero_re]
  exact ⟨.const _,by intro x y; norm_num⟩

variable [Fintype J] in
theorem QuadPoly.degree :
    QuadPoly (fun x => (evaluateReal (degreePart 2 F) (fun i => L i x)).re) := by
  have e (x : E) : evaluateReal (degreePart 2 F) (fun i => L i x) =
      ∑ m ∈ Ward.Scalar.pool J 2, SeriesGradient.term (degreePart 2 F) m (fun i => L i x) := by
    apply tsum_eq_sum
    intro m h
    have z : deg m ≠ 2 := fun d => h (d ▸ (show m ∈ Ward.Scalar.pool J (deg m)
      from Ward.Scalar.contains m))
    rw [SeriesGradient.term,degreePart,select_entry,if_neg z,zero_mul]
  simp_rw [e,Complex.re_sum]
  exact QuadPoly.sum _ _ (QuadPoly.monomial F L)

#print axioms QuadPoly.degree
end YMCS.Curvature.Block.Matching
end
