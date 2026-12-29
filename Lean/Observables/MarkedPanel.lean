import MarkedScale

/-!
# Keep the same bulk term for every exterior length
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
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]

def adjust (w : Mesh 1) (l a b : ℕ) (z : ℝ) (r : ℕ) :=
  exp (-((r:ℝ)+1) * (Vacuum.Forest.count (dim 1 a b) * Stress.offset w l + z*w.a))

def panel (w : Mesh 1) (l a b : ℕ) (z : ℝ) :=
  scaled (beta 1 w.a) l a b (adjust w l a b z)

def traceAt (Z₀ : Period → ℝ) (X Y z T : ℝ) :=
  exp (Stress.rect Z₀ T X Y - z*T)

lemma panel_eq (w : Mesh 1) (l a b r s : ℕ) (z : ℝ) :
    panel w l a b z r s = exp (Stress.panel w l (LengthChange.side r s) a b -
      z*(w.a * LengthChange.side r s)) := by
  rw [panel,scaled,adjust,adjust,← exp_add,
    ← exp_log (show 0 < mass (beta 1 w.a) l a b r s from (strict_trace _ (held w) _).2),← exp_add]
  congr 1
  simp only [Stress.panel,ShortTrace.normalized,LengthChange.side,LengthChange.mass,rect]
  rw [LengthChange.volume a b (r+1+s+1) (by omega)]
  push_cast
  ring

lemma panel_limit (f : Replicas.Profile l Z₀) (A B : Beam) (z : ℝ)
    {R S : Mesh 1 → ℕ} (p : 0 < T)
    (u : Stress.tracks Mesh.a BoxControl.fine (fun w => LengthChange.side (R w) (S w)) T) :
    Tendsto (fun w => panel w l (A.len w) (B.len w) z (R w) (S w)) BoxControl.fine
      (𝓝 (traceAt Z₀ A.size B.size z T)) := by
  have t := Stress.panel_limit (Q:=id) (M:=A.len) (J:=B.len)
    f BoxControl.shrinks A.pos B.pos A.reaches B.reaches _ p _ u
  unfold Stress.tracks at u
  exact (t.sub (u.const_mul z)).rexp.congr fun w => (panel_eq ..).symm

lemma mixed_time (q : 0 < n) (p : 0 < u) (b : 0 < v) :
    Stress.tracks Mesh.a BoxControl.fine
      (fun w => LengthChange.side (outer n u w) (outer n v w)) (length n+u+v) := by
  have h := joined (tag n u) (extra v) (tag_limit q p) (extra_limit b)
  unfold Stress.tracks at h ⊢
  refine h.congr fun w => ?_
  simp only [slots,outer,tag,LengthChange.side]
  congr 2
  omega

#print axioms panel_eq
#print axioms panel_limit
#print axioms mixed_time

end YMCS.Marked.InfiniteBox.Cylinder
