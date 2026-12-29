import LoopTimePanelPackets
/-!
# Joint packet operators give the observed mixed clover correlations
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

variable [CompleteSpace E] [CompleteSpace H]

theorem packet_short (p : List ℕ) : ‖b.packet p‖ ≤ 1 := by
  apply (b.packet p).opNorm_le_bound zero_le_one
  intro y
  let x := b.packet p y
  by_cases h : x = 0
  · exact (show ‖x‖ ≤ 1 * ‖y‖ by rw [h,norm_zero,one_mul]; exact norm_nonneg _)
  have e := norm_inner_le_norm (𝕜:=ℂ) (b.V x) (b.block p (b.V y))
  rw [← b.packet_inner,show b.packet p y = x from rfl,inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),b.V.norm_map,pow_two] at e
  have d := (b.block p).le_of_opNorm_le (b.block_unit p) (b.V y)
  rw [b.V.norm_map] at d
  exact le_of_mul_le_mul_left (e.trans (mul_le_mul_of_nonneg_left d (norm_nonneg _))) (norm_pos_iff.mpr h)

theorem clover_packet (p : List ℕ) (x y : Local) :
    Tendsto (fun i => observed C l i (clover x) (p,.inl y)) u
      (𝓝 ⟪a.J (χ x.source),b.packet p (a.J (χ y.source))⟫_ℂ) := by
  rw [b.packet_inner,b.local_vector,b.local_vector]
  exact b.toRepresentation.packet_reading [] p (.inl x) (.inl y)

theorem vacuum_packet (p : List ℕ) :
    b.packet p (a.J (χ InfiniteBox.empty)) =
      a.I (A.compressed p (project A.flow A.vacuum)) := by
  rw [a.common_vacuum,b.packet_reduces]

end Embedding

def Insertions (a : Motion K ψ A B χ) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (R : Kernel l u C) (ω : Labelled → H), Nonempty (Embedding a R ω)

theorem insertions (a : Motion K ψ A B χ) (e : (u : Filter Index) ≤ tower)
    (d : Law l μ u C Q₀ S) : Insertions a := by
  obtain ⟨R⟩ := kernel e d
  obtain ⟨H,g,j,f,v,h⟩ := R.hilbert
  obtain ⟨b⟩ := h.representation
  exact ⟨H,g,j,f,R,v,b.embeddings a d⟩

end Panel
end Mixed

#print axioms Mixed.Panel.Embedding.packet_short
#print axioms Mixed.Panel.Embedding.clover_packet
#print axioms Mixed.Panel.Embedding.vacuum_packet
#print axioms Mixed.Panel.insertions

end YMCS.Torus.WilsonLoop.Time
