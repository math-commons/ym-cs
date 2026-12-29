import TimeRoomScale

/-!
# Joint reflection estimate right up to the edge of the occupied region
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

theorem Room.joint (h : Room A B R P) (e : Tracks P E) (l : ℕ) :
    ∀ᶠ w in BoxControl.fine,
    ∀ (I : Type) (_ : Fintype I) (x : I → ℂ) (s : I → ℕ),
    ‖∑ i, x i * priced l A B R w (start R w+s i) *
      readAt l A B P E w (start R w+s i)‖^2 ≤
      control l A B R P E w *
      (∑ i, ∑ j, conj (x i)*x j * priced l A B R w (2+s i+s j)).re := by
  filter_upwards [h.all_sites e] with w ab I o x s
  let J := block A B R E w
  let F := piece w l P.labels J {base}
  have c : Continuous F := (cont ..).comp fill_cont
  have t := scaled_exterior (held w) l (A.len w) (B.len w) (R.len w)
    s F c x (adjust w l (A.len w) (B.len w) (charge l A B R w))
  have v (i) : LengthChange.avg (LengthChange.count (A.len w) (B.len w)
      (R.len w) (s i)) (beta 1 w.a) l F = readAt l A B P E w (start R w+s i) := by
    unfold F J
    rw [same_base (ab.2 (s i)) ab.1,base_eq,readAt]
    rw [show start R w+s i = LengthChange.side (R.len w) (s i) by
      unfold start LengthChange.side;omega]
    rfl
  have j := early_pack (LengthChange.count (A.len w) (B.len w) (R.len w) (R.len w))
    ab.1 base_front w l P.labels
  simp_rw [v,scale,show ∀ i, R.len w+1+s i+1 = start R w+s i from
    fun i => by unfold start;omega,
    show ∀ i j, s i+1+s j+1 = 2+s i+s j from fun i j => by omega] at t
  unfold F J at t
  rw [square_identify _ _ _ _ _ j.2] at t
  exact t

def component (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (A B R : Beam) (P : Plan m) (E : Coordinates m)
    (w : Mesh 1) (j : ℕ) := π₀ (readAt l A B P E w (start R w+j))

theorem Room.reflected (h : Room A B R P) (e : Tracks P E) (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) :
    ∀ᶠ w in BoxControl.fine, Reflected (priced l A B R w)
      (fun j => priced l A B R w (start R w+j) * component π₀ l A B R P E w j)
      2 (control l A B R P E w) := by
  filter_upwards [h.joint e l] with w y I o x s
  have b := y I o (fun i => (x i:ℂ)) s
  rw [Response.real_kernel] at b
  unfold component
  rw [← Response.project π₀ x (fun i => priced l A B R w (start R w+s i))
    (fun i => readAt l A B P E w (start R w+s i))]
  exact le_trans (sq_le_sq.mpr ((p _).trans (le_abs_self _))) b

#print axioms Room.joint
#print axioms Room.reflected

end YMCS.Marked.InfiniteBox.Cylinder.Interior
