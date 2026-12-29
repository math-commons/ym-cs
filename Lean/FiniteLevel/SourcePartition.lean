import SourcePowers
/-!
# The full complex Wilson coupling and its positive real restriction
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}
open Torus.WilsonLoop.Time.Ribbon Layer
namespace Perturb
variable {D c r : ℝ} {u : C(ℝ,ℂ)} {S : Finset (Place N)} {z : ℂ}

def complexZ (N : Shape) (s : ℂ) (k : ℤ) :=
  ∫ U : Field N, Complex.exp (-(s * energy U)) * determinant k U ∂prior N

lemma real_axis (N : Shape) (β : ℝ) (k : ℤ) : complexZ N β k = Z N β k := by
  simp [complexZ,Z,density,Torus.gauge,Complex.ofReal_exp]

theorem division (N : Shape) (β : ℝ) (k : ℤ) (z : ℂ) :
    ratio β k (univ : Finset (Place N)) z = complexZ N (β-z) k / Z N β k := by
  rw [ratio,reading,pairing_apply,expectation,complexZ]
  refine congrArg (fun u : ℂ => u / Z N β k) (integral_congr_ae (ae_of_all _ fun U => ?_))
  dsimp only
  rw [total_apply,sum_mark,density,Torus.gauge,Complex.ofReal_exp,Complex.ofReal_neg,
    Complex.ofReal_mul,show -(((β:ℂ)-z) * energy U) = -((β:ℂ)*energy U)+z * energy U by ring,
    Complex.exp_add]
  simp [Layer.eval]
  ring

theorem zero_free (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Funded N β k D c) {s : ℂ} (h : ‖s-β‖ ≤ radius β c (Fintype.card (Place N))) :
    complexZ N s k ≠ 0 := by
  rw [norm_sub_rev] at h
  have q := separation d b p w (S:=univ) (z:=(β:ℂ)-s) (by rwa [card_univ])
  rw [division,sub_sub_cancel] at q
  intro a
  rw [a,zero_div,norm_zero] at q
  norm_num at q

theorem real_change (N : Shape) (k : ℤ) (b : 0 ≤ β) (e : 0 ≤ β-x) :
    free β k (univ : Finset (Place N)) x =
      ↑(log (Z N (β-x) k).re - log (Z N β k).re) := by
  have a := strict_trace N b k
  have v := strict_trace N e k
  rw [free,division,← Complex.ofReal_sub,real_axis,v.1,a.1,← Complex.ofReal_div,
    ← Complex.ofReal_log (div_pos v.2 a.2).le,Real.log_div v.2.ne' a.2.ne']
  rfl

#print axioms real_axis
#print axioms division
#print axioms zero_free
#print axioms real_change

end Perturb

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
