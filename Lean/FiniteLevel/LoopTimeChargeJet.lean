import LoopTimeChargeContact
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
/-!
# Compact parameter derivatives for Haar variation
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {X : Type} [TopologicalSpace X] {F G : ℝ → X → ℂ} {f g : X → ℂ}

def Jet (F : ℝ → X → ℂ) (f : X → ℂ) : Prop :=
  Continuous F.uncurry ∧ ∃ D : ℝ → X → ℂ, Continuous D.uncurry ∧
    (∀ s x, HasDerivAt (fun t => F t x) (D s x) s) ∧ ∀ x, D 0 x = f x

namespace Jet

lemma const (p : Continuous f) : Jet (fun _ => f) (fun _ => 0) :=
  ⟨p.comp continuous_snd,fun _ _ => 0,continuous_const,fun _ _ => hasDerivAt_const _ _,fun _ => rfl⟩

lemma add (p : Jet F f) (q : Jet G g) :
    Jet (fun t x => F t x + G t x) (fun x => f x + g x) := by
  obtain ⟨a,D,b,c,e⟩ := p
  obtain ⟨u,E,v,w,y⟩ := q
  exact ⟨a.add u,fun s x => D s x + E s x,b.add v,fun s x => (c s x).add (w s x),
    fun _ => by simp only [e,y]⟩

lemma mul (p : Jet F f) (q : Jet G g) :
    Jet (fun t x => F t x * G t x) (fun x => f x * G 0 x + F 0 x * g x) := by
  obtain ⟨a,D,b,c,e⟩ := p
  obtain ⟨u,E,v,w,y⟩ := q
  exact ⟨a.mul u,fun s x => D s x * G s x + F s x * E s x,(b.mul u).add (a.mul v),
    fun s x => (c s x).mul (w s x),fun _ => by simp only [e,y]⟩

lemma pow (p : Jet F f) (m : ℕ) :
    Jet (fun t x => F t x ^ m) (fun x => m * F 0 x ^ (m-1) * f x) := by
  obtain ⟨a,D,b,c,e⟩ := p
  exact ⟨a.pow m,fun s x => m * F s x ^ (m-1) * D s x,
    (continuous_const.mul (a.pow _)).mul b,fun s x => (c s x).pow m,fun _ => by simp only [e]⟩

end Jet

end Charge

#print axioms Charge.Jet.const
#print axioms Charge.Jet.add
#print axioms Charge.Jet.mul
#print axioms Charge.Jet.pow

end YMCS.Torus.WilsonLoop.Time
