import LoopTimeMixedDelayed
/-!
# Isometric embeddings of both reconstructed sectors into the mixed completion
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

open Transfer
variable {K : Combined l u C S} {ψ : Test → E}
variable [CompleteSpace E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {A : Model S F} {B : CommonTime.Flow G} {χ : StateWord → G}

omit [CompleteSpace G] in
lemma Local.total (b : InfiniteBox.Realizes l χ) :
    Dense (Submodule.span ℂ (Set.range (fun x : Local => χ x.source)) : Set G) := by
  refine b.dense.mono (Submodule.span_mono ?_)
  rintro _ ⟨x,rfl⟩
  exact ⟨basic x,rfl⟩

structure Sectors (K : Combined l u C S) (ψ : Test → E) (A : Model S F)
    (B : CommonTime.Flow G) (χ : StateWord → G) where
  joint : Realized K ψ
  clovers : InfiniteBox.Theory l B χ
  I : Transfer.support A.flow →ₗᵢ[ℂ] E
  J : G →ₗᵢ[ℂ] E
  wires : ∀ w : Wire, I (w.realize A) = ψ (.inr w)
  locals : ∀ x : Local, J (χ x.source) = ψ (.inl x)

omit [CompleteSpace G] in
theorem Realized.sectors (a : Realized K ψ) (A : Model S F)
    (b : InfiniteBox.Theory l B χ) : Nonempty (Sectors K ψ A B χ) := by
  obtain ⟨I,d⟩ := embed (w:=fun w : Wire => ψ (.inr w)) (Wire.total A)
    (fun x y => by rw [a.inner,K.loops,Wire.inner])
  obtain ⟨J,e⟩ := embed (w:=fun x : Local => ψ (.inl x)) (Local.total b.products)
    (fun x y => by rw [a.inner,K.locals,b.products.inner])
  exact ⟨a,b,I,J,d,e⟩

namespace Sectors
omit [CompleteSpace E] [CompleteSpace G]
variable (a : Sectors K ψ A B χ)
include a

lemma evolution_wire (v : Wire) (s : ℝ≥0) :
    ψ (push s (.inr v)) = a.I ((reduced A.flow).T s (v.realize A)) := by
  rw [← Wire.evolve,a.wires]
  rfl

lemma evolution_local (x : Local) (s : ℝ≥0) :
    ψ (push s (.inl x)) = a.J (B.T s (χ x.source)) := by
  rw [a.clovers.shifts.2]
  exact (a.locals (x.later s)).symm

lemma norm_shift (x : Test) (s : ℝ≥0) : ‖ψ (push s x)‖ ≤ ‖ψ x‖ := by
  cases x with
  | inl v =>
    rw [a.evolution_local,← a.locals,a.J.norm_map,a.J.norm_map]
    exact B.contract _ _
  | inr v =>
    rw [a.evolution_wire,← a.wires,a.I.norm_map,a.I.norm_map]
    exact (reduced A.flow).contract _ _

lemma restart (x : Test) : ψ (push 0 x) = ψ x := by
  cases x with
  | inl v => rw [a.evolution_local,B.start,a.locals]
  | inr v => rw [a.evolution_wire,(reduced A.flow).start,a.wires]

lemma evolve_twice (x : Test) (s t : ℝ≥0) :
    ψ (push (s+t) x) = ψ (push s (push t x)) := by
  cases x with
  | inl v =>
    change _ = ψ (push s (.inl (v.later t)))
    rw [a.evolution_local,a.evolution_local,B.law,a.clovers.shifts.2 t]
    rfl
  | inr v =>
    change _ = ψ (push s (.inr (v.later t)))
    rw [a.evolution_wire,a.evolution_wire,(reduced A.flow).law,Wire.evolve]

end Sectors

end Mixed

#print axioms Mixed.Local.total
#print axioms Mixed.Realized.sectors
#print axioms Mixed.Sectors.evolution_wire
#print axioms Mixed.Sectors.evolution_local
#print axioms Mixed.Sectors.norm_shift
#print axioms Mixed.Sectors.restart
#print axioms Mixed.Sectors.evolve_twice

end YMCS.Torus.WilsonLoop.Time
