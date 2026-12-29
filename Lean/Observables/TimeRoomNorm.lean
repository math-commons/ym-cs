import TimeRoomSites

/-!
# The doubled reflected norm and the normalized moving product
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Interior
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
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}
variable {π₀ : ℂ →L[ℝ] ℝ}
variable {E : Coordinates m} {R : Beam}

def bound (l : ℕ) (A B R : Beam) (P : Plan m) (E : Coordinates m) (w : Mesh 1) :=
  normSq w l P (block A B R E w)

lemma norm_eq (G : Mesh 1 → Mesh 1) (l : ℕ) (w : Mesh 1) (P : Plan m) (E : Coordinates m) :
    normSq w l P (lattice (G w).sides E w) =
      (sign P * placed G l (pair P P) (doubled E E) w).re := by
  have a : sign P * placed G l (pair P P) (doubled E E) w =
      expectation (beta 1 w.a) l (fun U =>
        entry w l P (lattice (G w).sides E w) U *
        (sign P * entry w l P (reflectSite ∘ lattice (G w).sides E w) U)) := by
    unfold placed Torus.moment
    rw [← Shell.LocalPhase.expect_factor]
    refine congrArg (expectation (beta 1 w.a) (l:ℤ)) (funext fun U => ?_)
    rw [mul_left_comm (entry ..) (sign P),Fin.prod_univ_add]
    refine congrArg (sign P * ·) (congrArg₂ (· * ·) ?_ ?_)
    · exact prod_congr rfl fun j _ => by simp [pair,doubled];rfl
    refine prod_congr rfl fun j _ => ?_
    have e := mirror_lattice (G w).sides E E w j
    simp only [pair,Fin.append_right,Function.comp_apply]
    exact congrArg (fun x => Q w.a (beta 1 w.a) l w.ref (P.labels j) x U) e
  rw [normSq,← entry_pack,a]
  simp only [innerRP,entry_star]

lemma Room.bounded (h : Room A B R P) (e : Tracks P E) (l : ℕ) :
    Tendsto (bound l A B R P E) BoxControl.fine
      (𝓝 (rp l A.size B.size P (2*R.size))) := by
  have v := placed_limit l (Within.clear h h) (G:=rectangle (duplicate R) A B)
    (rect_limit (duplicate R) A B BoxControl.shrinks) (fun _ => rfl)
    (fun _ => rfl) (tracks_pair e e)
  exact ((Complex.continuous_re.tendsto _).comp (v.const_mul (sign P))).congr fun w =>
    (norm_eq (rectangle (duplicate R) A B) l w P E).symm

lemma reading_limit (l : ℕ) (e : Tracks P E) (h : Clear P (cell T A.size B.size))
    (y : Stress.tracks Mesh.a BoxControl.fine D₁ T) (b : ∀ w, 2 ≤ D₁ w) :
    Tendsto (fun w => readAt l A B P E w (D₁ w)) BoxControl.fine
      (𝓝 (torus l A.size B.size P T)) := by
  let S : Beam := ⟨D₁,b,T,h.1 2,y⟩
  exact placed_limit l h (G:=rectangle S A B) (rect_limit S A B BoxControl.shrinks)
    (fun _ => rfl) (fun _ => rfl) e

#print axioms norm_eq
#print axioms Room.bounded
#print axioms reading_limit

end YMCS.Marked.InfiniteBox.Cylinder.Interior
