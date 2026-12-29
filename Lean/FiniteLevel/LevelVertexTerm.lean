import LevelVertexPoint
/-!
# Equality of each rescaled monomial to the physical summand
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Vertex
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
lemma product (r : ℝ) (X : Modes l M) (a : Label l M) :
    Group.prodAt (words l M) a (Group.point r X) =
      ((5*r : ℝ) : ℂ)⁻¹ ^ (deg a.val.2) *
        YMCS.Occurrence.power (fun i => X i.1 i.2) a.val.2 := by
  change (∏ j, (5*r)⁻¹ • ((X (slotOf a.val.2 j).1 (slotOf a.val.2 j).2) : ℂ)) = _
  simp only [Complex.real_smul,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    slot_product,Complex.ofReal_inv]

theorem match_term (s : Scale l m H) (ht : 0 < t) (hd : 0 < δ)
    (G : RootIndex l M → HighSeries l M) (X : Modes l M) (a : Label l M) :
    Group.term (words l M) (c s t δ G) (Group.point (δ/t) X) a =
      summand G t (arg s t X) a.val := by
  have y : ((5*δ/scaleHigh s : ℝ) : ℂ) * ((5*(δ/t) : ℝ) : ℂ)⁻¹ = ((t/scaleHigh s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv,← Complex.ofReal_mul]
    congr 1
    have := positive_high s
    field_simp
  rw [Group.term,product,c,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_pow,summand,arg,value_scaled,← y,mul_pow]
  push_cast
  ring

#print axioms match_term

end Vertex

end YMCS.Level.PureGuard
