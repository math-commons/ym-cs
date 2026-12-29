import BeamCube
/-!
# A nonzero family of limiting spectral measures obeying the cube sum rule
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


variable {m : ℕ → ℕ} {a : ℕ → ℝ} (B : ∀ i, Cube (m i))

lemma total_limit {f : ℕ → Label → ℝ} {g : Label → ℝ}
    (h : ∀ y, Tendsto (fun i => f i y) atTop (𝓝 (g y))) :
    Tendsto (fun i => total (f i)) atTop (𝓝 (total g)) :=
  (((h (true,false)).add (h (true,true))).const_mul 2).add
    (((h (false,false)).add (h (false,true))).const_mul 3)

structure Joint (a : ℕ → ℝ) (φ : ℕ → ℕ) (ν : Label → FiniteMeasure Band) : Prop where
  increasing : StrictMono φ
  mass : total (fun y => heat (ν y) 0) = 4
  visible : ∃ y, 2/5 ≤ heat (ν y) 0
  at_zero (y) : Tendsto (fun i => ((B (φ i)).pick y).arc 0) atTop (𝓝 (heat (ν y) 0))
  at_date (y) (t : ℝ) (p : 0 < t) (j : ∀ i, Aux.T (m (φ i)))
      (h : Tendsto (fun i => a (φ i) * (j i).val) atTop (𝓝 t)) :
      Tendsto (fun i => ((B (φ i)).pick y).arc (j i)) atTop (𝓝 (heat (ν y) t))

theorem joint (b : ∀ i, 0 < a i) (w : Tendsto (fun i => a i * m i) atTop atTop) :
    ∃ φ ν, Joint B a φ ν := by
  obtain ⟨φ,ν,p,d⟩ := from_sources (fun i => (B i).pick) b w
  have h := total_limit (f:=fun i y => ((B (φ i)).pick y).arc 0) (fun y => (d y).2.1)
  have k : total (fun y => heat (ν y) 0) = 4 :=
    tendsto_nhds_unique h (tendsto_const_nhds.congr (fun i => (B (φ i)).balance.symm))
  exact ⟨φ,ν,p,k,floor _ k,fun y => (d y).2.1,fun y => (d y).2.2⟩

#print axioms total_limit
#print axioms joint

end Beam
end YMCS.Torus.WilsonLoop.Time
