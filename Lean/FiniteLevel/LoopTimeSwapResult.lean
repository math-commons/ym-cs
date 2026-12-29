import LoopTimeSwapLift
/-!
# Full mixed reconstruction under a scalar thermal hypothesis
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

namespace Chains
open Corridor

open CommonTime Transfer
variable [CompleteSpace E] {R : Kernel l u C} {ω : Chain u → E}
variable {r : ℕ}

structure Verified (A : System R ω) (e : (u : Filter Index) ≤ tower)
    (law : Law l μ u C Q₀ S) : Prop where
  pairs : ∀ x y, Tendsto (fun i => observed C l i x y) u (𝓝 ⟪ω x,ω y⟫_ℂ)
  gap : Gap (A.flow e law) μ
  regular : ∀ x, Continuous (fun t => (reduced (A.flow e law)).T t x)
  physicalGap : Gap (reduced (A.flow e law)) μ
  active : Active (reduced (A.flow e law)) ↔ Swap.Survives C l u

theorem verified (s : Scalar l r) (e : (u : Filter Index) ≤ tower)
    (prep : Prepared u l μ Prod.fst Prod.snd) (p : 0 < μ) (law : Law l μ u C Q₀ S)
    (A : System R ω) : Verified A e law :=
  ⟨fun x y => by rw [A.inner]; exact R.limit _ _,Swap.gap e prep law A s p,
    strong _,Swap.physical_gap e prep law A s p,Swap.active e prep law A⟩

def Full (e : (u : Filter Index) ≤ tower) (law : Law l μ u C Q₀ S) :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
    (_ : CompleteSpace F) (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G)
    (_ : CompleteSpace G) (W : Model S F) (D : Flow G) (χ : StateWord → G)
    (K : Combined l u C S) (O : Type) (_ : NormedAddCommGroup O) (_ : InnerProductSpace ℂ O)
    (_ : CompleteSpace O) (ψ : Test → O) (m : Motion K ψ W D χ)
    (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (P : Panel.Kernel l u C) (v : Panel.Labelled → H) (b : Panel.Embedding m P v)
    (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
    (R : Kernel l u C) (ω : Chain u → E) (A : System R ω),
    Nonempty (Lift A b.toRepresentation) ∧ Mixed.Verified m μ ∧ Verified A e law

theorem full (s : Scalar l r) (e : (u : Filter Index) ≤ tower)
    (prep : Prepared u l μ Prod.fst Prod.snd) (p : 0 < μ) (v : InfiniteBox.Decay l μ)
    (law : Law l μ u C Q₀ S) : Full e law := by
  obtain ⟨F,n,j,d,W⟩ := law.reconstructed
  obtain ⟨G,g,m,a,D,χ,q⟩ := (InfiniteBox.construct s).2.2
  obtain ⟨K,O,o,t,y,ψ,b,u₁⟩ := jointly e p v law W.some q
  obtain ⟨H,f,k,z,P,w,c,E,h,i,r,R,ω,A,B⟩ := extend_joint e law b
  exact ⟨F,n,j,d,G,g,m,a,W.some,D,χ,K,O,o,t,y,ψ,b,H,f,k,z,P,w,c,E,h,i,r,R,ω,A,
    B,u₁,verified s e prep p law A⟩

theorem common (s : Scalar l r) :
    InfiniteBox.Constructed l ∧ ∃ μ, 0 < μ ∧ InfiniteBox.Decay l μ ∧
      ∀ u : Ultrafilter Index, ∀ e : (u : Filter Index) ≤ tower,
        ∀ C : Family, ∃ Q S, ∃ law : Law l μ u C Q S, Full e law := by
  obtain ⟨μ,p,v,d⟩ := tower_scalar s
  refine ⟨InfiniteBox.construct s,μ,p,v,fun u e C => ?_⟩
  obtain ⟨Q,S,law⟩ := Bath.law s e (d e) p C
  exact ⟨Q,S,law,full s e (d e) p v law⟩

end Chains
end Mixed

#print axioms Mixed.Chains.verified
#print axioms Mixed.Chains.full
#print axioms Mixed.Chains.common

end YMCS.Torus.WilsonLoop.Time
