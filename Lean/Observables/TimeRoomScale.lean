import TimeRoomNorm

/-!
# Heat scaling when the reflected period is longer than the requested period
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

open Response (logAt)

def priced (l : ℕ) (A B R : Beam) := anchored (logAt l A B) (start R)

def charge (l : ℕ) (A B R : Beam) (w : Mesh 1) :=
  logAt l A B w (start R w) / start R w / w.a

def control (l : ℕ) (A B R : Beam) (P : Plan m) (E : Coordinates m) (w : Mesh 1) :=
  bound l A B R P E w * priced l A B R w (slots R.len w)

lemma scale (l : ℕ) (A B R : Beam) (w : Mesh 1) (r s : ℕ) :
    scaled (beta 1 w.a) l (A.len w) (B.len w)
      (adjust w l (A.len w) (B.len w) (charge l A B R w)) r s =
    priced l A B R w (r+1+s+1) := by
  rw [← panel,panel_eq,priced,anchored,Stress.Time.anchor,charge]
  have e := w.pos
  simp only [logAt,LengthChange.side]
  congr 2
  field_simp

lemma log_limit (f : Replicas.Profile l Z₀) (A B : Beam) :
    Stress.movingLimit Mesh.a BoxControl.fine (logAt l A B)
      (fun t => Stress.rect Z₀ t A.size B.size) :=
  Stress.panel_limit (Q:=id) (M:=A.len) (J:=B.len) f BoxControl.shrinks
    A.pos B.pos A.reaches B.reaches

lemma Room.controlled (h : Room A B R P) (e : Tracks P E) (f : Replicas.Profile l Z₀) :
    ∃ z : ℝ, 0 ≤ z ∧ ∀ᶠ w in BoxControl.fine, control l A B R P E w ≤ z^2 := by
  have y := Stress.Time.anchor_limit ⟨fun w => w.pos,BoxControl.shrinks⟩
    (log_limit f A B) R.pos (reach R)
  have t := (h.bounded e l).mul (y _ (mul_pos two_pos R.pos) _ (twin_reach R))
  generalize hx : rp l A.size B.size P (2*R.size) *
    Stress.Time.relative (fun t => Stress.rect Z₀ t A.size B.size) R.size (2*R.size) = x at t
  have a : x < (|x|+1)^2 := by nlinarith only [le_abs_self x,abs_nonneg x,sq_nonneg |x|]
  exact ⟨|x|+1,by positivity,(t.eventually (gt_mem_nhds a)).mono fun _ z => z.le⟩

#print axioms scale
#print axioms log_limit
#print axioms Room.controlled

end YMCS.Marked.InfiniteBox.Cylinder.Interior
