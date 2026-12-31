import JetTransport
import ViewCenter
/-!
# Centering and extending local connected fields

The representative is fixed by subtracting the value at the identity.
It is only truncated where the certified bound may fail. In particular
the extension is exact on every gauge translate of the retained chart.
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
variable {l : ℕ+} {k : ℤ} {τ : ℝ} {p : Setup l τ k} {M : Shape}
    {x : Site M} {f : Field M → ℂ} {B w : ℝ}

def center (f : Field M → ℂ) (V : Field M) := f V - f 1

def clipped (B : ℝ) (f : Field M → ℂ) (V : Field M) :=
  truncateAt B (f V)

lemma center_bound (h : Rated p x f B) (u : AngleSlot M → ℝ) (b : ‖u‖ ≤ p.c) :
    ‖center f (expPoint p.t u)‖ ≤ 2*B := by
  obtain ⟨z,k⟩ := h.point
  have e := k 0 (by simpa using p.room.live.le)
  rw [Continuation.exp_zero] at e
  exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans
    ((add_le_add (k u b) (by rwa [norm_sub_rev])).trans_eq (two_mul B).symm)

lemma clip_regular (m : Measurable f) (g : GaugeFixed f) (b : 0 ≤ B) :
    PricedField B (clipped B f) ∧ GaugeFixed (clipped B f) := by
  refine ⟨⟨Measurable.ite (measurableSet_le m.norm measurable_const) m measurable_const,?_⟩,?_⟩
  · intro V
    unfold clipped truncateAt
    split
    · assumption
    · simpa using b
  intro a V
  rw [clipped,clipped,g]

lemma centered_clip (h : Rated p x f B) :
    Rated p x (clipped (2*B) (center f)) B := by
  obtain ⟨z,X,c,e⟩ := h.shift (f 1)
  refine ⟨z,X,c,fun u b t => ?_⟩
  change evaluate _ X = clipped (2*B) (center f) (expPoint p.t u) - z
  rw [clipped,truncateAt,if_pos (center_bound h u b)]
  exact e u b t

lemma center_flat (h : Rated p x f B) (g : GaugeFixed f)
    {V : Field M} (e : Reenters p.t p.c V) :
    clipped (2*B) (center f) V = center f V := by
  obtain ⟨a,u,b,r⟩ := represented (p:=p) e
  have t := center_bound h u b
  rw [← r,center,g] at t
  exact if_pos t

lemma chart_one (h : Rated p x f B) (hw : 0 < w) (m : exp 8 * B ≤ w) :
    ChartFields p (fun _ : Fin 1 => x) (fun _ => f) (fun _ => w) := by
  obtain ⟨z,X,c,t⟩ := h.normalize hw
  refine ⟨fun _ => X,fun _ => z,?_,fun _ => t⟩
  rw [Fin.sum_univ_one]
  refine (mul_le_mul_of_nonneg_left c (exp_pos _).le).trans ?_
  rwa [← mul_div_assoc,div_le_one hw]

#print axioms centered_clip
#print axioms center_flat
#print axioms chart_one
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
