import JetFirstScale
import JetFirstGain
import JetRelayStep
/-!
# A first integration together with estimates from the remaining integrations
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
open Cluster
variable {r : Rule p} {X : Locations 2} {z R ρ m T γ ξ G C : ℝ}
  {I J : Laws M} {W : Laws N} {j n : ℕ} {s : Sample} {initial : Frame r X z → Prop}

structure Opening (r : Rule p) (X : Locations 2) (z ρ m : ℝ) (s : Sample)
    (initial : Frame r X z → Prop) (F : ℝ) where
  w : Layer r X z ρ
  d : State r X z w.Y w.β
  e : State r X z w.D.output w.F
  start : initial d.frame
  sample : d.sample w.I = s
  bare : w.J = Laws.start _ w.β k
  input : w.I = Laws.start _ w.β k
  front : Front ρ w.I d
  output : w.F = F
  step : w.Follows d e
  tight : PricedField (2*r.bond z w.F) e.ψ
  back : AllBack r X z m w.D.output w.F w.whole

namespace Opening
variable (o : Opening r X z ρ m s initial F)

def connected := o.w.whole.normalizedProbe o.e.ψ

def product := o.w.whole.normalizedProbe (fun U => o.e.φ 0 U * o.e.φ 1 U)

def direct := o.w.increment o.d

theorem field (a : o.d.ψ = (fun _ => 0)) (V : Field o.w.M) (b : Reenters p.t p.c V) :
    o.e.ψ V = (o.w.step o.d).covariance V - (o.w.step o.d).covariance 1 := by
  have q (Y : Field o.w.M) : o.w.connected o.d Y = (o.w.step o.d).covariance Y := by
    change (o.w.step o.d).conditional o.d.ψ Y + _ = _
    rw [a]
    simp [PairStep.conditional,markedPush,Comparison.Cut.applyK]
  rw [o.step.centered _ b,q,q]

theorem direct_eq (a : o.d.ψ = (fun _ => 0)) :
    o.direct = (o.w.step o.d).covariance 1 := by
  rw [direct,← o.w.at_identity]
  change (o.w.step o.d).conditional o.d.ψ 1 + _ = _
  rw [a]
  simp [PairStep.conditional,markedPush,Comparison.Cut.applyK]

theorem one_point (n : ℕ) (h : r.bond z F ≤ r.leaf (shrink z F n) F) :
    ‖o.connected‖ ≤ r.back m * (z^3 / F^(3*n+2)) := by
  rw [← o.output] at h
  conv_rhs => rw [← o.output]
  have v := shrink_pos o.w.hz o.w.fp n
  have u := shrink_le o.w.hz (r.threshold_one.trans o.w.floor) n
  rw [← shrink_units o.w.fp]
  exact (o.back _ v u).single v o.w.floor (o.e.bond.weaken h) o.e.valid o.e.zero
    (o.tight.relax (mul_le_mul_of_nonneg_left h (by norm_num)))

#print axioms field
#print axioms direct_eq
#print axioms one_point
end Opening
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
