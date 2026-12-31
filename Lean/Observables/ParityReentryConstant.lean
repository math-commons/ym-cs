import JetStationaryLinearity
import JetShadeSplit
/-!
# Constants drop out of the actual restricted conditional covariance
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
  {f g : Field (Cells.fine s.l s.M) → ℂ} (V : Field s.M)

lemma conditional_smul (a : ℂ) :
    s.conditional (fun U => a * f U) V = a * s.conditional f V := by
  rw [conditional,conditional,← mul_div_assoc]
  congr 1
  rw [markedPush,markedPush,Comparison.Cut.applyK,Comparison.Cut.applyK,
    ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by simp [Complex.real_smul]; ring

lemma conditional_const (a : ℂ) :
    s.conditional (fun _ => a) V = a *
      (s.window.cut.applyK (heat s.τ s.ε) s.laws.a V /
        s.window.cut.applyK (heat s.τ s.ε) s.laws.a V) := by
  have e := s.conditional_smul (f:=fun _ => 1) V a
  simpa only [conditional,markedPush,mul_one,one_mul] using e

theorem cross_constant (a : ℂ) :
    s.cross (fun _ => a) f V = 0 := by
  rw [cross,s.conditional_smul V,s.conditional_const V]
  by_cases h : s.window.cut.applyK (heat s.τ s.ε) s.laws.a V = 0
  · simp [conditional,h]
  rw [div_self h,mul_one,sub_self]

theorem cross_agree (f₀ g₀ : Field (Cells.fine s.l s.M) → ℂ)
    (hg : Bounded g) (uf : Bounded f₀) (ug : Bounded g₀)
    (a : ∀ U V, f U - f₀ U = f V - f₀ V)
    (b : ∀ U V, g U - g₀ U = g V - g₀ V) :
    s.cross f g V = s.cross f₀ g₀ V := by
  have c (x : ℂ) : Bounded (fun _ : Field (Cells.fine s.l s.M) => x) :=
    ⟨measurable_const,‖x‖,norm_nonneg _,fun _ => le_rfl⟩
  have e : f = fun U => (f 1 - f₀ 1) + f₀ U := funext fun U => (sub_eq_iff_eq_add.mp (a U 1))
  have d : g = fun U => (g 1 - g₀ 1) + g₀ U := funext fun U => (sub_eq_iff_eq_add.mp (b U 1))
  conv_lhs => rw [e,s.cross_add V (c _) uf hg,s.cross_constant,zero_add]
  rw [d,s.cross_add_right V (c _) ug uf,s.cross_comm f₀ (fun _ => _),s.cross_constant,zero_add]

#print axioms cross_constant
#print axioms cross_agree
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
