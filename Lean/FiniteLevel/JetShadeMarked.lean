import JetShadeRest
/-!
# Testing the same density against projected marks of different sizes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep
open Carry
variable {k : ℤ} (s : PairStep k)

open YMCS.Curvature.Scales
variable {f g : Field (Cells.fine s.l s.M) → ℂ} {b c : ℝ}

def cross (f g : Field (Cells.fine s.l s.M) → ℂ) (V : Field s.M) :=
  s.conditional (fun U => f U * g U) V - s.conditional f V * s.conditional g V

def shiftAt (f : Field (Cells.fine s.l s.M) → ℂ) :=
  s.conditional f 1 - f 1

lemma cross_eq : s.covariance = s.cross (s.φ 0) (s.φ 1) := by
  have h : sampleWord s.φ univ = (fun U => s.φ 0 U * s.φ 1 U) := by
    funext U
    exact Fin.prod_univ_two _
  funext V
  rw [covariance,pairAverage,h]
  rfl

lemma order_cost (n : ℕ) :
    (YMCS.Curvature.Jet.coefficient (2*n) / s.p.ε * s.ε)^(2*n) =
      powerPrice s.p.ε (2*n) / s.output^n := by
  have e : s.ε^2 = s.output⁻¹ := eq_inv_of_mul_eq_one_right s.scale
  rw [mul_pow,pow_mul s.ε,e,inv_pow,← div_eq_mul_inv]
  rfl

structure TestField (i : Fin 2) (f : Field (Cells.fine s.l s.M) → ℂ) (b : ℝ) : Prop where
  valid : Bounded f ∧ GaugeFixed f
  pos : 0 < b
  rated : Rated s.p (s.q i) f b

lemma other_chart (u : s.TestField 0 f b) (v : s.TestField 1 g c) :
    ChartFields s.p s.q ![f,g] ![Carry.weight b,Carry.weight c] := by
  obtain ⟨a,X,x,r⟩ := u.rated.normalize (weight_pos u.pos)
  obtain ⟨z,Y,y,t⟩ := v.rated.normalize (weight_pos v.pos)
  refine ⟨![X,Y],![a,z],?_,?_⟩
  · rw [Fin.sum_univ_two]
    refine (mul_le_mul_of_nonneg_left (add_le_add x y) (exp_pos _).le).trans_eq ?_
    have := u.pos
    have := v.pos
    unfold Carry.weight
    field_simp
    norm_num
  intro i
  fin_cases i
  · exact r
  exact t

def other (u : s.TestField 0 f b) (v : s.TestField 1 g c) : PairStep k :=
  { s with φ := ![f,g]
           w := ![Carry.weight b,Carry.weight c]
           valid := by intro i; fin_cases i; exact u.valid; exact v.valid
           wp := by intro i; fin_cases i; exact weight_pos u.pos; exact weight_pos v.pos
           chart := s.other_chart u v }

def carryOne (u : s.TestField 0 f b) : s.Inherited where
  field _ := f
  w _ := Carry.weight b
  q _ := s.q 0
  valid _ := u.valid
  wp _ := weight_pos u.pos
  chart := chart_one u.rated (weight_pos u.pos)
    (by
      rw [Carry.weight,mul_assoc]
      exact le_mul_of_one_le_left (mul_pos (exp_pos _) u.pos).le (by norm_num))

def otherCarry (u : s.TestField 0 f b) (v : s.TestField 1 g c) : (s.other u v).Inherited :=
  (s.other u v).carryOne (f:=f) (b:=b) ⟨u.valid,u.pos,u.rated⟩

#print axioms order_cost
#print axioms other
#print axioms otherCarry
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
