import SlabRankStable

/-!
# The selected combination on the long and short lattices
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

variable {δ : ℝ}

lemma lab_eq (w : Mesh 1) (l : ℕ) (W : Fin m → StateWord)
    (A : ∀ i, Fin (W i).count → Site N) (q : Cut N r)
    (F : Fin m → Plane.Interior N r → ℂ)
    (g : ∀ i U, F i (early q U) = entry w l (W i).data (A i) U) :
    (fun z => square q (beta 1 w.a) l (Padding.blend F z)) = quad (labForm w l W A) := by
  let Y := fun i => entry w l (W i).data (A i)
  funext z
  have h (U) : Padding.blend F z (early q U) = Padding.blend Y z U :=
    sum_congr rfl fun i _ => congrArg _ (g i U)
  exact (square_identify _ _ _ _ _ h).trans (inner_blend _ _ Y (fun _ => entry_cont ..) _)

theorem lab_rank (w : Mesh 1) (l : ℕ) (q : 0 < m) (y : 0 < δ) (W : Fin m → StateWord)
    (u : s = r+1+r) (e : t = r+1+(r+1+r))
    (A : ∀ i, Fin (W i).count → Site (rect a b r r))
    (B : ∀ i, Fin (W i).count → Site (rect a b t t))
    (g : ∀ i j, margin r 2 (A i j)) (h : ∀ i j, Together (A i j) (B i j)) :
    RankTest m δ (Padding.factor (beta 1 w.a) l a b r r s) (Padding.factor (beta 1 w.a) l a b r s t)
      (LengthChange.price (beta 1 w.a) l a b r s)
      (quad (labForm w l W (fun i j => B i j + Sewing.atTime _ (r+1))))
      (quad (labForm w l W A)) := by
  let F := fun i => inset w l (W i).data (A i)
  have z := square_rank (held w) q l a b u e F
    (fun i => (entry_cont w l (W i).data (A i)).comp fill_cont) y
  have j := lab_eq w l W A (LengthChange.count a b r r) F
    (fun i => entry_early _ (g i) w l (W i).data)
  have k := lab_eq w l W (fun i j => B i j + Sewing.atTime _ (r+1))
    (LengthChange.count a b t t) (central e F)
    (fun i => placed_inset e (h i) (g i) w l (W i).data)
  rw [← j,← k]
  exact z

def ranksAt (l : ℕ) (W : Fin m → StateWord) (δ : ℝ) (a c : ℕ) (w : Mesh 1) :=
  RankTest m δ (toll l a a c (c+c) w) (toll l a a c a w)
    (LengthChange.price (beta 1 w.a) l (full w a) (full w a) (cut w c) (cut w (c+c)))
    (quad (labForm w l W (locations (sheet w a a) W (fun i => shifted (W i).data c) w)))
    (quad (labForm w l W (locations (sheet w a c) W (fun i => round (W i).data) w)))

theorem rank_mesh (l : ℕ) (q : 0 < m) (y : 0 < δ) (W : Fin m → StateWord)
    (v : 0 < c) (e : a = c+c+c) (p : ∀ i, Fits (W i).data ((c:ℝ)/3)) :
    ∀ᶠ w in BoxControl.fine, ranksAt l W δ a c w := by
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    sheet_margin (P:=(W i).data) v (by omega : c ≤ a) j ((W i).upper.2 j)
      (abs_lt.mp ((p i).2.2 j 2)).2))] with w z
  have b := cut_sum w v (show c < c+c by omega)
  have u := cut_sum w v (show c < a by omega)
  rw [show c+c-c = c by omega] at b
  rw [show a-c = c+c by omega] at u
  have j : cut w a = cut w c + 1 + (cut w c + 1 + cut w c) := by omega
  unfold ranksAt toll locations
  rw [show c+c-c = c by omega,show a-c = c+c by omega]
  simp_rw [shifted_lattice]
  exact lab_rank w l q y W b j _ _ (fun i k => (z i k).1) (fun i k => (z i k).2)

#print axioms lab_eq
#print axioms lab_rank
#print axioms rank_mesh

end YMCS.Marked.InfiniteBox
