import BeamSamples
import BeamRatio
/-!
# A fixed four-sample inequality in place of the late exponential tolerance
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]

variable {n d m : ℕ → ℕ} {a : ℕ → ℝ} {C : ∀ i, Channel (n i)}
variable {r K : ℝ} {μ : FiniteMeasure Band}

structure Four (C : ∀ i, Channel (n i)) (d m : ℕ → ℕ) (r : ℝ) : Prop where
  grows : Tendsto m atTop atTop
  fits : ∀ᶠ i in atTop, (m i+3)*d i ≤ n i
  ratio : ∀ᶠ i in atTop,
    bend (C i).curve (d i) (m i+1) ≤ r*bend (C i).curve (d i) (m i)

theorem Four.late (h : Four C d m r) (q : 0 < r) : Late C d m r 24 := by
  refine ⟨h.grows,h.fits.mono (fun i v => ?_),?_⟩
  · exact (Nat.mul_le_mul_right _ (by omega : m i+2 ≤ m i+3)).trans v
  filter_upwards [h.fits,h.ratio] with i w b
  exact (C i).ratio q w b

def Early (C : ∀ i, Channel (n i)) (d : ℕ → ℕ) (ε : ℝ) : Prop :=
  ∀ᶠ i in atTop, ε ≤ (C i).curve (d i) - (C i).curve (2*d i)

variable {B : ∀ i, Cube (n i)} {φ : ℕ → ℕ} {ν : Label → FiniteMeasure Band} {y : Label}

lemma Joint.initial (z : Joint B a φ ν) (u : Tendsto (fun i => a i*d i) atTop (𝓝 1))
    (h : Late (n:=n) (fun i => (B i).pick y) d m r K) {ε : ℝ}
    (g : Early (n:=n) (fun i => (B i).pick y) d ε) :
    ε ≤ heat (ν y) 1 - heat (ν y) 2 := by
  have w := z.grid u h
  have b := (w 1 (by decide)).sub (w 2 (by decide))
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul] at b
  exact ge_of_tendsto b (z.increasing.tendsto_atTop.eventually g)

theorem Joint.four (z : Joint B a φ ν) (u : Tendsto (fun i => a i*d i) atTop (𝓝 1))
    (h : Four (n:=n) (fun i => (B i).pick y) d m r) (q : 0 < r) (b : r < 1)
    {ε : ℝ} (l : 0 < ε) (g : Early (n:=n) (fun i => (B i).pick y) d ε) :
    0 < (ν y : Measure Band) active ∧ Cut (ν y) r := by
  refine ⟨(activity _ (s:=1) (t:=2) zero_lt_one (by norm_num)).mp (sub_pos.mp ?_),
    z.charged u (h.late q) q b⟩
  exact l.trans_le (z.initial u (h.late q) g)

#print axioms Four.late
#print axioms Joint.initial
#print axioms Joint.four

end Beam
end YMCS.Torus.WilsonLoop.Time
