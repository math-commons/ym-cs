import SplitLimit

/-!
# A fixed marked signal in the presence of spectral splitting
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}
open YMCS.Five.Exterior.Slab YMCS.Five.Exterior.Slab.Reading
open Five.Exterior.LimitRank
variable {δ : ℝ}
variable {μ z : ℝ}

open YMCS.Five.Exterior.Slab.Band

theorem Sized.split_bound (f : Replicas.Profile l Z₀) (h : Valid P) (s : Scalar l r)
    (t : Trace (Stress.rect Z₀)) (u : Stair (Stress.rect Z₀) d (unitSize n) J ε)
    (v : Sized l P n H) :
    dist (plane l P) (view l P n n n) ≤ splitCharge J*H*ε :=
  split_estimate f h s t u v.1 v.2.1
    (((octet_limit l h v.1).norm.eventually (gt_mem_nhds v.2.2)).mono fun _ e => e.le)

def SplitSignal (l n : ℕ) (J ε : ℝ) :=
  ∃ (x : StateWord) (H K : ℝ), let A := placedPair x x
    let B := placedPair (advance x 1) x
    Sized l A n H ∧ Sized l B n K ∧
      splitCharge J*(H+K)*ε < dist (view l A n n n) (view l B n n n)

theorem SplitSignal.survives (f : Replicas.Profile l Z₀) (s : Scalar l r)
    (t : Trace (Stress.rect Z₀)) (u : Stair (Stress.rect Z₀) d (unitSize n) J ε)
    (v : SplitSignal l n J ε) : Survives l := by
  obtain ⟨x,H,K,h,k,b⟩ := v
  refine (tests s).mpr ⟨x,fun e => ?_⟩
  have c := h.split_bound f (validPair ..) s t u
  have m := k.split_bound f (validPair ..) s t u
  rw [dist_comm,e] at c
  exact b.not_ge ((dist_triangle _ _ _).trans ((add_le_add c m).trans_eq (by ring)))

#print axioms Sized.split_bound
#print axioms SplitSignal.survives

end YMCS.Marked.InfiniteBox.FiniteRead
