import TightBound

/-!
# Identifying the reflected two-copy observation at the actual block positions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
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
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


def sites (P : Plan m) : Coordinates m := fun w j i => Shell.blocks (P.pos j i) w

lemma track (h : Valid P) : Tracks P (sites P) := by
  intro j i
  simpa only [sites,Int.cast_natCast,id_eq] using Shell.block_length (r:=id) BoxControl.shrinks (h.2 j i)

lemma locate (N : Shape) (P : Plan m) (w : Mesh 1) :
    lattice N (sites P) w = nodes N w P := by
  funext j i
  simp [nodes,lattice,sites]

lemma one_pack (x : Fin m → Site N) (P : Plan m) (w : Mesh 1) (l : ℕ) :
    pack w l P.labels x {base} = entry w l P x := by
  funext U
  have h (j) : Board.site (x j) base = x j := by ext; simp [Board.site,base]
  simp only [pack,entry,prod_singleton,h]

lemma read_pair (G : Mesh 1 → Mesh 1) (l : ℕ) (w : Mesh 1) (P : Plan m) :
    (InfiniteBox.sign P * placed G l (pair P P) (doubled (sites P) (sites P)) w) =
      innerRP (beta 1 w.a) l (pack w l P.labels (nodes (G w).sides w P) {base})
        (pack w l P.labels (nodes (G w).sides w P) {base}) := by
  rw [one_pack,← locate]
  unfold placed Torus.moment innerRP
  rw [← Shell.LocalPhase.expect_factor]
  refine congrArg (expectation (beta 1 w.a) (l:ℤ)) (funext fun U => ?_)
  rw [entry_star,mul_left_comm (entry ..) (InfiniteBox.sign P),Fin.prod_univ_add]
  refine congrArg (InfiniteBox.sign P * ·) (congrArg₂ (· * ·) ?_ ?_)
  · exact prod_congr rfl fun j _ => by simp [pair,doubled];rfl
  refine prod_congr rfl fun j _ => ?_
  have e := mirror_lattice (G w).sides (sites P) (sites P) w j
  simp only [pair,Fin.append_right,Function.comp_apply]
  exact congrArg (fun x => Q w.a (beta 1 w.a) l w.ref (P.labels j) x U) e

lemma read_norm (q : 0 < n) (l : ℕ) (w : Mesh 1) (P : Plan m) :
    ‖InfiniteBox.sign P * placed (grid q) l (pair P P) (doubled (sites P) (sites P)) w‖ =
      ‖observation l P n n n mirror w‖ := by
  rw [read_pair,pair_norm _ _ _ _ base_front base_front]
  rfl

#print axioms track
#print axioms locate
#print axioms one_pack
#print axioms read_pair
#print axioms read_norm

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
