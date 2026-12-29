import LoopTimeMixedUnit
/-!
# One Hilbert space, two embedded sectors, shared vacuum and a common physical gap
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

open CommonTime

structure Verified (a : Motion K ψ A B χ) (μ : ℝ) : Prop where
  observed : ∀ x y, Tendsto (fun i => matrix C l i x y) u (𝓝 ⟪ψ x,ψ y⟫_ℂ)
  continuous : ∀ x, Continuous (fun t => a.D.T t x)
  vacuum : a.J (χ InfiniteBox.empty) = a.I (project A.flow A.vacuum)
  unit : ‖a.J (χ InfiniteBox.empty)‖ = 1
  fixed : invariant a.D (a.J (χ InfiniteBox.empty))
  gap : Gap a.D μ
  active : Active a.D ↔ InfiniteBox.Survives l ∨ Signal S

theorem Motion.verified (a : Motion K ψ A B χ)
    (p : 0 < μ) (h : InfiniteBox.Decay l μ) (b : Law l μ u C Q₀ S) : Verified a μ := by
  refine ⟨fun x y => ?_,a.strong,a.common_vacuum,a.vacuum.1,a.vacuum.2,
    a.gaps.mpr ⟨(a.clovers.gap _ p).mpr h,b.gap _ A⟩,a.joint_active⟩
  rw [a.joint.inner]
  exact K.limit _ _

def Joint (l : ℕ) (μ : ℝ) (u : Ultrafilter Index) (C : Family)
    (S : Grid.Data) (A : Model S F) (B : Flow G) (χ : StateWord → G) :=
  ∃ (K : Combined l u C S) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (v : Test → H) (a : Motion K v A B χ), Verified a μ

theorem jointly (e : (u : Filter Index) ≤ tower) (p : 0 < μ) (h : InfiniteBox.Decay l μ)
    (b : Law l μ u C Q₀ S) (A : Model S F) (c : InfiniteBox.Theory l B χ) :
    Joint l μ u C S A B χ := by
  obtain ⟨K⟩ := combined e b
  obtain ⟨H,g,j,d,v,m⟩ := K.hilbert
  obtain ⟨r⟩ := m.sectors A c
  obtain ⟨a⟩ := r.motion
  exact ⟨K,H,g,j,d,v,a,a.verified p h b⟩

def Recorded (l : ℕ) (μ : ℝ) (u : Ultrafilter Index) (C : Family)
    (Q₀ : ProbabilityMeasure TraceBox) (S : Grid.Data) :=
  Law l μ u C Q₀ S ∧ ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
    (_ : CompleteSpace F) (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G)
    (_ : CompleteSpace G) (A : Model S F) (B : Flow G) (χ : StateWord → G), Joint l μ u C S A B χ

theorem common {r : ℕ} (s : Scalar l r) :
    InfiniteBox.Constructed l ∧ ∃ μ, 0 < μ ∧ InfiniteBox.Decay l μ ∧
      ∀ u : Ultrafilter Index, (u : Filter Index) ≤ tower →
        ∀ C : Family, ∃ Q S, Recorded l μ u C Q S := by
  obtain ⟨z,μ,p,h,k⟩ := Bath.common s
  refine ⟨z,μ,p,h,fun u e C => ?_⟩
  obtain ⟨Q,S,b⟩ := k u e C
  obtain ⟨F,n,j,d,A⟩ := b.reconstructed
  obtain ⟨G,m,i,a,B,χ,c⟩ := z.2.2
  exact ⟨Q,S,b,F,n,j,d,G,m,i,a,A.some,B,χ,jointly e p h b A.some c⟩

end Mixed

#print axioms Mixed.Motion.verified
#print axioms Mixed.jointly
#print axioms Mixed.common

end YMCS.Torus.WilsonLoop.Time
