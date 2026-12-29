import WilsonSpaceTorusContinuity
import Mathlib.Analysis.Calculus.Deriv.Star
/-!
# A common holomorphy strip for two independent thermal dates
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time



def tube (s t : Date) :=
  Complex.re ⁻¹' Set.Ioo
    (max (-s.val/2) (-t.val/2)) (min ((1-s.val)/2) ((1-t.val)/2))

lemma tube_open (s t : Date) : IsOpen (tube s t) :=
  isOpen_Ioo.preimage Complex.continuous_re

lemma tube_connected (s t : Date) : IsPreconnected (tube s t) :=
  ((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected

lemma tube_real (s t : Date) {z : ℂ} (h : z ∈ tube s t) :
    s.val + 2*z.re ∈ Set.Ioo (0:ℝ) 1 ∧ t.val + 2*z.re ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := max_lt_iff.mp h.1
  obtain ⟨c,d⟩ := lt_min_iff.mp h.2
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma tube_zone (s t : Date) {z : ℂ} (h : z ∈ tube s t) :
    position s.val + z ∈ zone ∧ position t.val + z ∈ zone := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := tube_real s t h
  simp only [zone,Set.mem_setOf_eq,Set.mem_Ioo,position,
    Complex.add_re,Complex.ofReal_re]
  constructor <;> constructor <;> linarith

lemma tube_zero (s t : Date) : (0:ℂ) ∈ tube s t := by
  have a := s.property
  have b := t.property
  rw [tube,Set.mem_preimage,Set.mem_Ioo,Complex.zero_re,max_lt_iff,lt_min_iff]
  constructor <;> constructor <;> linarith [a.1,a.2,b.1,b.2]

lemma tube_imaginary (s t : Date) (x : ℝ) : (x:ℂ)*Complex.I ∈ tube s t := by
  simpa only [tube,Set.mem_preimage,Complex.zero_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,mul_zero,zero_mul,sub_zero] using tube_zero s t

lemma tube_conj (s t : Date) {z : ℂ} (h : z ∈ tube s t) : conj z ∈ tube s t := by
  rwa [tube,Set.mem_preimage,Complex.conj_re]

#print axioms tube_open
#print axioms tube_connected
#print axioms tube_zone
#print axioms tube_imaginary
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
