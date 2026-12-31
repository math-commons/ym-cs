import ParitySignDegree
import ParityPolarForm
/-!
# Mixed derivative of a charged degree-two series
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Degrees YMCS.SeriesGradient
namespace RootJet
open YMCS.SpatialCost
variable {J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Series J)
    (L : J → E →L[ℝ] ℝ)

def mono (m : J →₀ ℕ) (x : E) :=
  (SeriesGradient.term (degreePart 2 F) m (fun i => L i x)).im

lemma mono_eq (m : J →₀ ℕ) {i j : Σ _ : J, ℕ} (n : i ≠ j) (h : slots m = {i,j}) (x : E) :
    mono F L m x = (entry m (degreePart 2 F)).im * (L i.1 x * L j.1 x) := by
  simp [mono,SeriesGradient.term,h,prod_insert,n,Complex.mul_im]

lemma poly (m : J →₀ ℕ) : QuadPoly (mono F L m) := by
  by_cases e : deg m = 2
  · obtain ⟨i,j,n,h⟩ := card_eq_two.mp e
    have a : mono F L m = fun x => (entry m (degreePart 2 F)).im * (L i.1 x * L j.1 x) :=
      funext (mono_eq F L m n h)
    rw [a]
    refine QuadPoly.scale ⟨(Poly.lin _).mul (Poly.lin _),fun x y => ?_⟩ _
    simp only [map_add,map_sub,map_zero]
    ring
  have k : mono F L m = fun _ => 0 := by
    funext x
    simp only [mono,SeriesGradient.term,degreePart,select_entry,if_neg e,zero_mul,Complex.zero_im]
  rw [k]
  exact ⟨.const _,by intro x y; norm_num⟩

variable [Fintype J]

def form (x : E) := (evaluateReal (degreePart 2 F) (fun i => L i x)).im

theorem read (x : E) : form F L x = ∑ m ∈ Ward.Scalar.pool J 2, mono F L m x := by
  unfold form mono
  rw [← Complex.im_sum]
  congr 1
  apply tsum_eq_sum
  intro m h
  have z : deg m ≠ 2 := fun d => h (d ▸ (show m ∈ Ward.Scalar.pool J (deg m)
    from Ward.Scalar.contains m))
  rw [SeriesGradient.term,degreePart,select_entry,if_neg z,zero_mul]

theorem quad : QuadPoly (form F L) := by
  rw [show form F L = _ from funext (read F L)]
  exact QuadPoly.sum _ _ (poly F L)

#print axioms mono_eq
#print axioms read
#print axioms quad
end RootJet
end YMCS.Curvature.Block.Matching
end
