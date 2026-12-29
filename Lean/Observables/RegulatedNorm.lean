import RegulatedPositions

/-!
# Reflected norm convergence for arbitrary tracked positions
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
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.Slab.AlongTime (residual residual_anti residual_nn)
variable {β ε δ z : ℝ} {sp : Spectrum (Stress.rect Z₀)}
variable {N₀ : Mesh 1 → ℕ} {Y₀ : ℕ → ℝ}
variable {J : Coordinates m}

lemma tracked_matrix (G : Mesh 1 → Mesh 1) (l : ℕ) (w : Mesh 1) (P : Plan m) (D : Plan n) (J : Coordinates m) (I : Coordinates n) :
    sign D * placed G l (pair P D) (doubled J I) w =
      expectation (beta 1 w.a) l (fun U =>
        entry w l P (lattice (G w).sides J w) U *
        (sign D * entry w l D (reflectSite ∘ lattice (G w).sides I w) U)) := by
  unfold placed Torus.moment
  rw [← Shell.LocalPhase.expect_factor]
  refine congrArg (expectation (beta 1 w.a) (l:ℤ)) (funext fun U => ?_)
  rw [mul_left_comm (entry ..) (sign D),Fin.prod_univ_add]
  refine congrArg (sign D * ·) (congrArg₂ (· * ·) ?_ ?_)
  · exact prod_congr rfl fun j _ => by simp [pair,doubled];rfl
  refine prod_congr rfl fun j _ => ?_
  have e := mirror_lattice (G w).sides J I w j
  simp only [pair,Fin.append_right,Function.comp_apply]
  exact congrArg (fun x => Q w.a (beta 1 w.a) l w.ref (D.labels j) x U) e

def trackedNorm (G : Mesh 1 → Mesh 1) (l : ℕ) (P : Plan m) (J : Coordinates m) (w : Mesh 1) :=
  normSq w l P (lattice (G w).sides J w)

lemma tracked_identity (G : Mesh 1 → Mesh 1) (l : ℕ) (w : Mesh 1) (P : Plan m)
    (J : Coordinates m) :
    trackedNorm G l P J w = (sign P * placed G l (pair P P) (doubled J J) w).re := by
  rw [trackedNorm,normSq,← entry_pack,tracked_matrix]
  simp only [innerRP,entry_star]

lemma tracked_limit (A B D : Beam) (l : ℕ) (j : Tracks P J)
    (h : Clear (pair P P) (cell D.size A.size B.size)) :
    Tendsto (trackedNorm (rectangle D A B) l P J) BoxControl.fine
      (𝓝 (rp l A.size B.size P D.size)) := by
  have v := placed_limit l h (G:=rectangle D A B) (rect_limit D A B BoxControl.shrinks)
    (fun _ => rfl) (fun _ => rfl) (tracks_pair j j)
  exact ((Complex.continuous_re.tendsto _).comp (v.const_mul (sign P))).congr fun w =>
    (tracked_identity _ _ _ _ _).symm

#print axioms tracked_matrix
#print axioms tracked_identity
#print axioms tracked_limit

end YMCS.Marked.InfiniteBox.Cylinder
