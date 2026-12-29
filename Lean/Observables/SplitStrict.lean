import SplitPass

/-!
# Strict inequalities give simultaneous measurements on arbitrarily fine meshes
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

theorem split_strict (f : Replicas.Profile l Z₀)
    (v : mainCost (Stress.rect Z₀) d (unitSize n) < ε^2)
    (h : SplitSignal l n J ε) : SplitPass l d n J ε := by
  haveI := BoxControl.fine_live
  obtain ⟨x,H,K,a,b,e⟩ := h
  let A := placedPair x x
  let B := placedPair (advance x 1) x
  let z := splitCharge J*(H+K)*ε
  let w := dist (view l A n n n) (view l B n n n)
  let U := ‖octet l A n‖
  let V := ‖octet l B n‖
  have g : U < H^8 := a.2.2
  have j : V < K^8 := b.2.2
  have t : z < w := e
  let γ := min (min (H^8-U) (K^8-V)) (w-z) / 2
  have q : 0 < γ := half_pos (lt_min (lt_min (sub_pos.mpr g) (sub_pos.mpr j))
    (sub_pos.mpr t))
  have r : γ < min (min (H^8-U) (K^8-V)) (w-z) := half_lt_self (by unfold γ at q; linarith)
  obtain ⟨s,c⟩ := lt_min_iff.mp r
  obtain ⟨i,k⟩ := lt_min_iff.mp s
  have C := (octet_limit l (validPair ..) a.1).norm.add_const γ
  have D := (octet_limit l (validPair ..) b.1).norm.add_const γ
  have E := (view_limit l (inside (validPair ..) a.1 a.1 a.1) a.1.1 a.1.1 a.1.1).dist
    (view_limit l (inside (validPair ..) b.1 b.1 b.1) b.1.1 b.1.1 b.1.1)
  refine ⟨x,H,K,γ,a.1,b.1,a.2.1,b.2.1,q,Eventually.frequently ?_⟩
  have i' : 0 < 2*n := by have := a.1.1;omega
  have e' := count_limit f d a.1.1 i' i'
  rw [size_double] at e'
  filter_upwards [e'.eventually (gt_mem_nhds v),
    C.eventually (gt_mem_nhds (show U+γ < H^8 by linarith only [i])),
    D.eventually (gt_mem_nhds (show V+γ < K^8 by linarith only [k])),
    E.eventually (lt_mem_nhds (show z+γ < w by linarith only [c]))] with w r u v b'
  exact ⟨r.le,u.le,v.le,b'.le⟩

#print axioms split_strict

end YMCS.Marked.InfiniteBox.FiniteRead
