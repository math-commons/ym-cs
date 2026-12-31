import ParityMarkLimit
import ParityBareStep
/-!
# The quadratic probes of the physical clovers

Both the reference subtraction and any other additive constant cancel
in the probe. The remaining scale is β times the cube of d/a.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1} (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M)

lemma flat_Y {N : Shape} (β : ℝ) (x : Site N) (e : Label) :
    Y β (1:Field N) x e = 0 := by
  simp [Y,clover,leafSine,leaf,Torus.face,Torus.path]

def multiplier (a β d : ℝ) := β * (d/a)^3

theorem field_probe {N : Shape} (a β d : ℝ) (m : ℕ+) (x : Site N) (e : Label)
    (A : Fields N) :
    Tendsto (Probe.second (fun t => field a β 1 m d e x (Wilson.path A t))) (𝓝[≠] 0)
      (𝓝 ((multiplier a β d * Clover.leading A x e:ℝ):ℂ)) := by
  have k : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa using
      (continuous_neg : Continuous (fun t : ℝ => -t)).tendsto 0),
      by filter_upwards [self_mem_nhdsWithin] with t h; exact neg_ne_zero.mpr h⟩
  have f := Clover.Y_limit (Clover.path_tangent A) β x e
  have p := ((f.add (f.comp k)).div_const 2).const_mul (((d:ℂ) / (a:ℂ))^3)
  have eq : ((d:ℂ)/(a:ℂ))^3 *
      ((β * (Clover.leading A x e:ℂ) + β * (Clover.leading A x e:ℂ)) / 2) =
        ((multiplier a β d * Clover.leading A x e:ℝ):ℂ) := by
    rw [multiplier]
    push_cast
    ring
  rw [eq] at p
  apply p.congr'
  filter_upwards with t
  simp only [Probe.second,field,Q,Wilson.path_origin,flat_Y,Function.comp_apply,
    Complex.ofReal_neg,div_eq_mul_inv,mul_pow,← inv_pow]
  ring

variable {r : PairStep.Inherited s} (v : Resolution r)

def highInput (v : Resolution r) (Z : Free s.l s.M ⊕ Fin 2 → Colour.Triple) :=
  highField (pairCore v) (BoundMarks.highClip v.P Z)

theorem mark_physical (i : Fin 2) {a β d : ℝ} {m : ℕ+}
    {x : Site (fine s.l s.M)} {e : Label}
    (f : s.φ i = field a β 1 m d e x) (Z : Free s.l s.M ⊕ Fin 2 → Colour.Triple) :
    v.markQuad i Z = ((multiplier a β d * Clover.leading (highInput v Z) x e:ℝ):ℂ) := by
  have h := mark_limit v i Z
  have eq : s.explore (pairCore v) (s.φ i) (BoundMarks.highClip v.P Z) =
      fun t => field a β 1 m d e x (Wilson.path (highInput v Z) t) := by
    funext t
    rw [PairStep.explore,f,high_path]
    rfl
  rw [eq] at h
  exact tendsto_nhds_unique h ((field_probe a β d m x e (highInput v Z)).mono_left
    (nhdsGT_le_nhdsNE 0))

#print axioms field_probe
#print axioms mark_physical
end YMCS.Torus.ParityClover.Bare
end
