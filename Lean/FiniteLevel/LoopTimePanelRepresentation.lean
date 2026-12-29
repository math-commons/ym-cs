import LoopTimePanelContraction
/-!
# A single commuting family of self-adjoint contractions on the larger space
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Panel

variable {R : Kernel l u C} {ω : Labelled → E}

variable [CompleteSpace E]

structure Representation (R : Kernel l u C) (ω : Labelled → E) extends Realized R ω where
  M : ℕ → E →L[ℂ] E
  norm : ∀ j, ‖M j‖ ≤ 1
  insert : ∀ j x, M j (ω x) = ω (label j x)

theorem Realized.representation (h : Realized R ω) : Nonempty (Representation R ω) := by
  choose M p d using h.map
  exact ⟨h,M,p,d⟩

namespace Representation
variable (b : Representation R ω)
include b

theorem selfadjoint (j : ℕ) : IsSelfAdjoint (b.M j) := by
  change ContinuousLinearMap.adjoint (b.M j) = b.M j
  apply ContinuousLinearMap.ext_on b.total
  rintro _ ⟨x,rfl⟩
  apply b.toRealized.ext
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,b.insert,b.insert,b.inner,b.inner,R.balance]

omit [CompleteSpace E]

theorem commute (j k : ℕ) : Commute (b.M j) (b.M k) := by
  change (b.M j).comp (b.M k) = (b.M k).comp (b.M j)
  apply ContinuousLinearMap.ext_on b.total
  rintro _ ⟨x,rfl⟩
  apply b.toRealized.ext
  intro y
  simp only [ContinuousLinearMap.comp_apply,b.insert,b.inner]
  exact R.commute _ _ _ _

lemma mark (x : History) (j : ℕ) :
    b.M j (ω (line x)) = ω (line (History.mark j x)) := by
  apply b.toRealized.ext
  intro y
  rw [b.insert,b.inner,b.inner,R.line_insert]

theorem packet_apply (v : List ℕ) (x : Seed) :
    (v.map b.M).prod (ω (plain x)) = ω (v,x) := by
  induction v with
  | nil => rfl
  | cons j d ih =>
    change b.M j ((d.map b.M).prod (ω (plain x))) = _
    rw [ih,b.insert]
    rfl

theorem packet_reading (v w : List ℕ) (x y : Seed) :
    Tendsto (fun i => observed C l i (v,x) (w,y)) u
      (𝓝 ⟪(v.map b.M).prod (ω (plain x)),(w.map b.M).prod (ω (plain y))⟫_ℂ) := by
  rw [b.packet_apply,b.packet_apply,b.inner]
  exact R.limit _ _

end Representation

end Panel
end Mixed

#print axioms Mixed.Panel.Realized.representation
#print axioms Mixed.Panel.Representation.selfadjoint
#print axioms Mixed.Panel.Representation.commute
#print axioms Mixed.Panel.Representation.mark
#print axioms Mixed.Panel.Representation.packet_apply
#print axioms Mixed.Panel.Representation.packet_reading

end YMCS.Torus.WilsonLoop.Time
