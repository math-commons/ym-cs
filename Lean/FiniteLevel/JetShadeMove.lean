import JetShadePolar
/-!
# Transport of the imaginary part through one conditional integration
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

variable {n : ℕ} {φ : Fin n → Field (Cells.fine s.l s.M) → ℂ}
  {q : Fin n → Site (Cells.fine s.l s.M)} {w : Fin n → ℝ}
  {a B b : ℝ} {A : Locations 2} {i : Fin 2}
  {C : Field s.M → Field (Cells.fine s.l s.M)}

theorem run_odd (four : Fourth s.p B a) (edge : ClassicalEdge s.p s.B s.E C)
    (good : regularMarks φ) (hw : ∀ i, 0 < w i)
    (chart : ChartFields s.p q φ w) (j : Fin n)
    (site : q j = address _ A i)
    (old : Runs s.p a s.A s.β A i (oddPart (φ j)) b) :
    Runs s.p a s.B.output s.output A i (oddPart (s.conditional (φ j)))
      (b/(s.l.val:ℝ)^4 + B*s.fee (w j)) := by
  have r := (s.conditional_regular (good j).1 (good j).2).2
  have orbit := diff_orbits s.move edge.center (good j).2 r
  let f := fun U => s.conditional (φ j) U - φ j (C U)
  have z : Rated s.p (address s.M A i) f (s.fee (w j)) := by
    obtain ⟨X,t,v⟩ := s.fee_paid good hw chart j
    simp only [Function.comp_apply,site,address_parent] at t
    refine ⟨0,X,t,fun u h k => ?_⟩
    simp only [v u h k,f,sub_zero,edge.center.read (good j).2 h]
  have o : OnOrbits s.p (oddPart f) :=
    fun U V h k q => congrArg (fun z : ℂ => Complex.I * (z.im:ℂ)) (orbit U V h k q)
  refine ((old.advance edge).sum (Carry.inject four (s.fee_pos (hw j)).le o (odd_price z))).agree 0 ?_
  intro U _
  simp only [Function.comp_apply,oddPart,f,Complex.sub_im,Complex.ofReal_sub]
  ring

namespace Inherited
variable {s} (v : s.Inherited)

lemma odd_combined : oddPart v.combined = (fun U =>
    oddPart (s.conditional (v.field 0)) U + oddPart s.covariance U) := by
  funext U
  simp only [oddPart,combined,Complex.add_im,Complex.ofReal_add,mul_add]

lemma change_eq : v.change = s.shiftAt (v.field 0) := by
  rw [change,rest_at_one,mean,Continuation.exp_zero]
  rfl

#print axioms run_odd
#print axioms odd_combined
end Inherited
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
