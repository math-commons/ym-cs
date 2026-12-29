import BeamSix
import LoopTimeAuxCCSurvival
/-!
# Strict positive decay of the combined curve above its limiting floor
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

variable {n d m : ℕ → ℕ} {a : ℕ → ℝ} {B : ∀ i, Cube (n i)}
variable {r s : ℝ} {ν : Label → FiniteMeasure Band} {φ : ℕ → ℕ}

def floorValue (ν : Label → FiniteMeasure Band) :=
  2*(ν (true,false) : Measure Band).real still +
  3*(ν (false,false) : Measure Band).real still

theorem floor_limit (ν : Label → FiniteMeasure Band) :
    Tendsto (jointHeat ν) atTop (𝓝 (floorValue ν)) :=
  ((stationary_edge _).const_mul 2).add ((stationary_edge _).const_mul 3)

lemma Lit.above (l : Lit ν) {t : ℝ} (v : 0 < t) :
    0 < jointHeat ν t - floorValue ν := by
  have k (p : Bool) := still_lower (ν (p,false)) v
  obtain ⟨p,h⟩ := l
  have u := (activity _ v (show t < t+1 by linarith)).mpr h
  have y := (still_lower (ν (p,false)) (show 0 < t+1 by linarith)).trans_lt u
  unfold jointHeat floorValue
  cases p <;> linarith [k true,k false]

lemma Window.along (h : Window B d m r) (l : StrictMono φ) :
    Window (n:=n ∘ φ) (fun i => B (φ i)) (d ∘ φ) (m ∘ φ) r :=
  ⟨h.grows.comp l.tendsto_atTop,l.tendsto_atTop.eventually h.fits,
    l.tendsto_atTop.eventually h.ratio⟩

lemma First.along (h : First B d) (l : StrictMono φ) :
    First (n:=n ∘ φ) (fun i => B (φ i)) (d ∘ φ) := by
  obtain ⟨ε,c,v⟩ := h
  exact ⟨ε,c,l.tendsto_atTop.eventually v⟩

theorem Joint.envelope (z : Joint B a φ ν) (p : ∀ i, 0 < a i)
    (u : Tendsto (fun i => a i*d i) atTop (𝓝 1))
    (w : Tendsto (fun i => a i*n i) atTop atTop)
    (l : First B d) (h : Window B d m r) (q : 0 < r) (b : r < 1)
    {t : ℝ} (v : 0 < t) :
    0 < jointHeat ν t - floorValue ν ∧ jointHeat ν t - floorValue ν ≤ 2*r^t := by
  have g := z.pairGrid p u w
  refine ⟨(g.first.mpr (l.along z.increasing)).above v,?_⟩
  have k (y : Bool) := ((h.along z.increasing).cut g q b y).decay q.le v
  have f := congrArg (fun x => x*r^t) z.forward
  unfold jointHeat floorValue
  linarith only [k true,k false,f]

#print axioms floor_limit
#print axioms Lit.above
#print axioms Joint.envelope

end Beam
end YMCS.Torus.WilsonLoop.Time
