import CutEstimate
import InfiniteCloverTheory

/-!
# Finite-rank integrated tests on one physical grid imply the clover construction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace


open LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {l r : ℕ} {S R s : ℝ} {J : ℕ+} {Q : ℕ → ℝ}

def PanelBound (r : ℕ) (Q : ℕ → ℝ) (s : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (n : ℕ) (p : ι → ℝ)
    (P F D : FieldM ι (Fin n)) (w : ℕ → ℝ) (c v ε K : ℝ),
    Cover p P F D c r ∧ Ordered p F w ∧ Estimate p P v ∧
    bill p P D c v ≤ r.factorial*ε ∧ 0 ≤ ε ∧
    (∀ i, 0 < i → i ≤ r+1 →
      |Q i| ≤ 1 ∧ |Q i - Exterior.power w (range n) i| ≤ K*i) ∧
    ε + K*((r:ℝ)+1) ≤ s

theorem PanelBound.upper (a : PanelBound r Q s) : coefficient Q (r+1) ≤ s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,o,k,b,j,t,u⟩ := a
  exact (integrated_exterior h o k b j t).trans u

def IntegratedGrid (l : ℕ) (S R : ℝ) (r : ℕ) (J : ℕ+) :=
  ∃ᶠ o in base S (tiny R J),
    rawDrop 1 l r (replicateSides (fun _ => J) o) ≤ dropCap r ∧
    ∀ i < J.val, ∀ j < J.val,
      PanelBound r (rawMoment 1 l (replicateSides (gridCopies r J i j) o)) (gridTolerance r)

theorem IntegratedGrid.pass (z : 0 < R) (h : IntegratedGrid l S R r J) :
    GridPass 1 l S r J := by
  refine ⟨R,z,h.mono fun o e => ?_⟩
  exact ⟨e.1,fun i hi j hj => (e.2 i hi j hj).upper⟩

theorem IntegratedGrid.scalar (b : 0 < S) (z : 0 < R) (j : 0 < r)
    (f : GridFits r J) (h : IntegratedGrid l S R r J) : ThermalBound.Scalar l r :=
  Padding.grid_scalar b j f (h.pass z)

theorem IntegratedGrid.construct (b : 0 < S) (z : 0 < R) (j : 0 < r)
    (f : GridFits r J) (h : IntegratedGrid l S R r J) :
    InfiniteBox.Constructed l ∧ Padding.Spectral l := by
  have s := h.scalar b z j f
  exact ⟨InfiniteBox.construct s,Padding.spectral s⟩

#print axioms PanelBound.upper
#print axioms IntegratedGrid.pass
#print axioms IntegratedGrid.scalar
#print axioms IntegratedGrid.construct

end YMCS.Five.Exterior.Slab.Integrated
