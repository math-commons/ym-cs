import LongSharp
import SlabRankDimension

/-!
# Rank test on fixed-base meshes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W₀ : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}
variable {δ : ℝ} {F₀ : Period → ℝ}

def Word.forget (x : Word S) : StateWord := ⟨_,x.data,x.upper.1.inj,x.upper.2⟩

def words (W : Fin m → Word S) := fun i => (W i).forget

def ranksAt (l : ℕ) (W : Fin m → Word S) (δ : ℝ) (a c : ℕ) (w : Mesh 1) :=
  RankTest m δ (toll S l c (c+c) w) (toll S l c a w)
    (LengthChange.price (beta 1 w.a) l ((spatial S.px).len w) ((spatial S.py).len w) (cut w c) (cut w (c+c)))
    (quad (labForm w l (words W) (locations (strip S w a) (words W) (fun i => shifted (W i).data c) w)))
    (quad (labForm w l (words W) (locations (strip S w c) (words W) (fun i => round (W i).data) w)))

theorem rank_mesh (l : ℕ) (q : 0 < m) (y : 0 < δ) (W : Fin m → Word S)
    (v : 0 < c) (e : a = c+c+c) (p : ∀ i, Within S (W i).data ((c:ℝ)/3)) :
    ∀ᶠ w in BoxControl.fine, ranksAt l W δ a c w := by
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    strip_margin (P:=(W i).data) S v (by omega : c ≤ a) j ((W i).upper.2 j)
      ((p i).2.2 j)))] with w z
  have b := cut_sum w v (show c < c+c by omega)
  have u := cut_sum w v (show c < a by omega)
  rw [show c+c-c = c by omega] at b
  rw [show a-c = c+c by omega] at u
  have j : cut w a = cut w c + 1 + (cut w c + 1 + cut w c) := by omega
  unfold ranksAt toll locations
  rw [show c+c-c = c by omega,show a-c = c+c by omega]
  simp_rw [shifted_lattice]
  exact lab_rank w l q y (words W) b j _ _ (fun i k => (z i k).1) (fun i k => (z i k).2)

#print axioms rank_mesh

end YMCS.Marked.InfiniteBox.Cylinder
