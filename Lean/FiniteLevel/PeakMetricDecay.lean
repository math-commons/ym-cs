import PeakMetricZero
/-!
# The axis-coefficient argument of ForceDecay for the actual plaquette symbol
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

open YMCS.FourierMinimum
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
open YMCS.Torus.Schur.Window
open YMCS.Ward.Path
open scoped ComplexConjugate
variable {C : Schur.Cov M} {β τ : ℝ} {p : Mode M} {ζ : ℂ}

open YMCS.Torus.Schur (Cov Orbit)
theorem all_metrics (ht : 0 < τ) :
    MeshCauchy.Uniform (fun y : Datum × (Axis × Axis) => fun z => y.1.metric τ z y.2.1 y.2.2) := by
  choose r b h t w using fun j : Axis × Axis => Datum.metric_uniform τ ht.le j.1 j.2
  obtain ⟨a,_,u⟩ := exists_min_image univ r univ_nonempty
  obtain ⟨d,_,v⟩ := exists_max_image univ b univ_nonempty
  refine ⟨r a,b d,h a,t d,?_⟩
  rintro ⟨x,j⟩ z hz
  have e := w j x z (hz.trans (u j (mem_univ _)))
  exact ⟨e.1,e.2.trans (v j (mem_univ _))⟩

def plaquetteKernel (C : Cov M) (x : Site M) (i j : Axis) :=
  rowCoef x fun q => (multiplier C q i j:ℂ)

theorem plaquetteKernel_axis (ht : 0 < τ) :
    ∃ s B : ℝ, 0 < s ∧ 0 < B ∧
    ∀ {M : Shape} {β : ℝ} {C : Cov M}, Orbit τ M β C →
    ∀ (x : Site M) (i j k : Axis),
      Real.exp (|((x k).valMinAbs:ℝ)| * s/(2*Real.pi)*Real.log 2) *
      ‖plaquetteKernel C x i j‖ ≤ 2*B := by
  obtain ⟨r,B,h,e,w⟩ := all_metrics ht
  obtain ⟨b,p,g⟩ := Datum.separated τ ht.le
  refine ⟨min (min r b) 1,B,by positivity,e,?_⟩
  intro N y D o x i j k
  obtain ⟨n,d,a,_,t,f⟩ := o.formula_all
  let X : Mode N → Datum := fun q => ⟨N,q,k,n,d,a,t⟩
  refine axis_coefficient x _ (fun q z => (X q).metric τ z i j)
    (by positivity) e.le (min_le_right _ _) ?_ ?_
  · exact fun q z l => w (X q,i,j) z (le_min_iff.mp (le_min_iff.mp l).1).1
  intro c z u l q
  exact shifted_metric (X q) (D:=D) (Schur.history (o.history ht)).2.1 f u (le_min_iff.mp l).2
    (g (X q) z (le_min_iff.mp (le_min_iff.mp l).1).2) i j

#print axioms all_metrics
#print axioms plaquetteKernel_axis

end YMCS.Peak.Lattice
