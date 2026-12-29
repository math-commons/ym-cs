import LoopTimePanelCompression
/-!
# Products on the full time-zero space and their reduction to the joint dynamics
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

open Transfer
variable {K : Combined l u C S} {ψ : Test → E}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {A : Model S F} {B : CommonTime.Flow G} {χ : StateWord → G}

variable {a : Motion K ψ A B χ}

variable {R : Kernel l u C}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ω : Labelled → H}

namespace Embedding
variable (b : Embedding a R ω)
include b

def block (p : List ℕ) : H →L[ℂ] H := (p.map b.M).prod

lemma block_unit (p : List ℕ) : ‖b.block p‖ ≤ 1 := by
  induction p with
  | nil => exact (b.block []).opNorm_le_bound zero_le_one (fun _ => by rw [one_mul]; exact le_rfl)
  | cons i p ih =>
    change ‖b.M i * b.block p‖ ≤ 1
    exact (norm_mul_le _ _).trans (mul_le_one₀ (b.norm i) (norm_nonneg _) ih)

lemma block_commute (j : ℕ) (p : List ℕ) : Commute (b.M j) (b.block p) := by
  induction p with
  | nil => exact Commute.one_right _
  | cons k p ih => exact (b.toRepresentation.commute j k).mul_right ih

lemma block_wilson (p : List ℕ) (x : F) :
    b.block p (b.W x) = b.W (A.block p x) := by
  induction p with
  | nil => rfl
  | cons j p h =>
    change b.M j (b.block p (b.W x)) = _
    rw [h,b.intertwine]
    rfl

variable [CompleteSpace H]

lemma block_selfadjoint (p : List ℕ) : IsSelfAdjoint (b.block p) := by
  induction p with
  | nil => exact IsSelfAdjoint.one _
  | cons j p h =>
    change IsSelfAdjoint (b.M j * b.block p)
    rw [IsSelfAdjoint,star_mul,h,b.toRepresentation.selfadjoint j]
    exact (b.block_commute j p).eq.symm

variable [CompleteSpace E]

def packet (p : List ℕ) : E →L[ℂ] E :=
  (ContinuousLinearMap.adjoint b.V.toContinuousLinearMap).comp
    ((b.block p).comp b.V.toContinuousLinearMap)

lemma packet_apply (p : List ℕ) (x : E) :
    b.packet p x = ContinuousLinearMap.adjoint b.V.toContinuousLinearMap (b.block p (b.V x)) := rfl

theorem packet_reduces (p : List ℕ) (x : Transfer.support A.flow) :
    b.packet p (a.I x) = a.I (A.compressed p x) := by
  rw [b.packet_apply,b.physical,b.block_wilson,b.project_W]
  rfl

theorem packet_inner (p : List ℕ) (x y : E) :
    ⟪x,b.packet p y⟫_ℂ = ⟪b.V x,b.block p (b.V y)⟫_ℂ := by
  rw [b.packet_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem packet_adjoint (p : List ℕ) : IsSelfAdjoint (b.packet p) := by
  change ContinuousLinearMap.adjoint (b.packet p) = b.packet p
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  have d : ContinuousLinearMap.adjoint (b.block p) = b.block p := b.block_selfadjoint p
  rw [ContinuousLinearMap.adjoint_inner_left,b.packet_inner,← inner_conj_symm (b.packet p x),
    b.packet_inner,inner_conj_symm,← ContinuousLinearMap.adjoint_inner_left,d]

end Embedding

end Panel
end Mixed

#print axioms Mixed.Panel.Embedding.block_unit
#print axioms Mixed.Panel.Embedding.block_commute
#print axioms Mixed.Panel.Embedding.block_wilson
#print axioms Mixed.Panel.Embedding.block_selfadjoint
#print axioms Mixed.Panel.Embedding.packet_apply
#print axioms Mixed.Panel.Embedding.packet_reduces
#print axioms Mixed.Panel.Embedding.packet_inner
#print axioms Mixed.Panel.Embedding.packet_adjoint

end YMCS.Torus.WilsonLoop.Time
