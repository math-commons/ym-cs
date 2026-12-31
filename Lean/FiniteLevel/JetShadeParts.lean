import JetCarryGrow
import LevelSeries
/-!
# Real and imaginary projections in the spatially weighted norm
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

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open YMCS.SpatialCost Torus.WilsonFree

def evenPart (f : Field M → ℂ) (U : Field M) : ℂ := (f U).re
def oddPart (f : Field M → ℂ) (U : Field M) : ℂ := Complex.I * (f U).im

lemma split_parts (f : Field M → ℂ) (U : Field M) :
    evenPart f U + oddPart f U = f U := by
  simp only [evenPart,oddPart,mul_comm Complex.I,Complex.re_add_im]

lemma odd_norm (f : Field M → ℂ) (U : Field M) : ‖oddPart f U‖ = |(f U).im| := by
  simp [oddPart]

lemma valid_parts (h : Bounded f ∧ GaugeFixed f) :
    (Bounded (evenPart f) ∧ GaugeFixed (evenPart f)) ∧
    (Bounded (oddPart f) ∧ GaugeFixed (oddPart f)) := by
  obtain ⟨b,m,t⟩ := h.1.bound
  have q := h.1.meas
  refine ⟨⟨⟨Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp q),
    b,m,fun U => ?_⟩,fun a U => by rw [evenPart,evenPart,h.2]⟩,
    ⟨⟨measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (Complex.continuous_im.measurable.comp q)),b,m,fun U => ?_⟩,
      fun a U => by rw [oddPart,oddPart,h.2]⟩⟩
  · rw [evenPart,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (t U)
  rw [odd_norm]
  exact (Complex.abs_im_le_norm _).trans (t U)

lemma project {x : Site M} (h : Rated p x f b) (t : ℝ) (u : |t| = 1)
    (op : ℂ → ℂ) (e : ∀ z, op z = (1/2:ℝ) • (z + t • conj z)) :
    Rated p x (op ∘ f) b := by
  obtain ⟨z,X,c,r⟩ := h
  refine ⟨op z,(1/2:ℝ) • (X+t • reflected X),?_,fun v q k => ?_⟩
  · rw [scaleCost,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    refine (mul_le_mul_of_nonneg_left (addCost _ _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
    rw [scaleCost,u,one_mul,reflect_cost]
    linarith
  change Evaluation.test _ _ = _
  rw [map_smul,map_add,map_smul]
  change (1/2:ℝ) • (evaluate _ X + t • evaluate _ (reflected X)) = _
  rw [reflect_eval _ (unit_real v k),r v q k,Complex.star_def]
  simp only [Function.comp_apply,e,map_sub,Complex.real_smul]
  ring

lemma even_price {x : Site M} (h : Rated p x f b) : Rated p x (evenPart f) b := by
  refine project h 1 (by simp) (fun z => (z.re:ℂ)) ?_
  intro z
  apply Complex.ext <;> simp [Complex.real_smul]
  ring

lemma odd_price {x : Site M} (h : Rated p x f b) : Rated p x (oddPart f) b := by
  refine project h (-1) (by simp) (fun z => Complex.I * (z.im:ℂ)) ?_
  intro z
  apply Complex.ext <;> simp [Complex.real_smul]
  ring

#print axioms valid_parts
#print axioms odd_price
#print axioms even_price
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
