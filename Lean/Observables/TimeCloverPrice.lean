import TimeCloverMesh

/-!
# One normalization for all exterior counts at each mesh
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Response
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

def powerAt (l : ℕ) (A B : Beam) (n : ℕ) := anchored (logAt l A B) (countAt n)

def rate (l : ℕ) (A B : Beam) (n : ℕ) (w : Mesh 1) :=
  logAt l A B w (countAt n w) / countAt n w / w.a

lemma base_one (l : ℕ) (A B : Beam) (n : ℕ) (w : Mesh 1) :
    powerAt l A B n w (countAt n w) = 1 := by
  have h : (countAt n w:ℝ) ≠ 0 := by
    exact_mod_cast (by have := width n w;omega : countAt n w ≠ 0)
  rw [powerAt,anchored,Stress.Time.anchor,mul_div_cancel₀ _ h,sub_self,exp_zero]

lemma panel_power (l : ℕ) (A B : Beam) (n : ℕ) (w : Mesh 1) (r s : ℕ) :
    scaled (beta 1 w.a) l (A.len w) (B.len w)
      (adjust w l (A.len w) (B.len w) (rate l A B n w)) r s =
    powerAt l A B n w (LengthChange.side r s) := by
  rw [← panel,panel_eq,powerAt,anchored,Stress.Time.anchor,rate]
  have e := w.pos
  simp only [logAt]
  congr 2
  field_simp

lemma kernel_power (l : ℕ) (A B : Beam) (n : ℕ) (w : Mesh 1) (r s : ℕ) :
    scaled (beta 1 w.a) l (A.len w) (B.len w)
      (adjust w l (A.len w) (B.len w) (rate l A B n w)) (cut w n + r) (cut w n + s) =
    powerAt l A B n w (countAt n w+r+s) := by
  rw [panel_power]
  congr 1
  unfold countAt LengthChange.side
  omega

lemma same_power (l : ℕ) (A B : Beam) (n : ℕ) (w : Mesh 1) (s : ℕ) :
    scaled (beta 1 w.a) l (A.len w) (B.len w)
      (adjust w l (A.len w) (B.len w) (rate l A B n w)) (cut w n) (cut w n + s) =
    powerAt l A B n w (countAt n w+s) := by
  simpa only [add_zero] using kernel_power l A B n w 0 s

#print axioms base_one
#print axioms panel_power
#print axioms kernel_power
#print axioms same_power

end YMCS.Marked.InfiniteBox.Cylinder.Response
