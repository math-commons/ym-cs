import CloverShellCubeTail
/-! The full cube and its half-period partner for comparing arbitrary rectangular boxes at the same bare coupling. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open YMCS.StripPrice YMCS.StripPrice.Cut
open Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open Torus.Bridge.Chart
variable {i r j : ℕ} {f : Probe}
open Torus.Vacuum Torus.Vacuum.Forest
variable {w : Field N → ℝ} {s T : ℝ} {d : Axis}
variable {C D : ℝ}

def slab (i : ℕ) : Shape := fun d => Bridge.Chart.length (if d = 0 then 2*i else 4*i)

lemma slab_dim (h : 0 < i) (d : Axis) :
    (slab i d).val = if d = 0 then 2*i else 4*i := by
  change max 1 (if d = 0 then 2*i else 4*i) = _
  split <;> omega

lemma slab_half (h : 0 < i) : Forest.Coupling.Half (2*i-1+1) (slab i) := by
  intro d
  rw [slab_dim h]
  split <;> omega

lemma slab_full (h : 0 < i) : Forest.Coupling.Full (2*i-1+1) (board 1 i) := by
  intro d
  rw [board_dim h]
  omega

lemma larger_flag (h : 0 < i) (s : ℝ) (d j : Axis) : block (2*i-1) j (flag d s) := by
  intro U V t
  exact flag_block d s j U V (fun x a u v => t x a (by omega) (fun y => by have := v y; omega))

def hit (w : Field N → ℝ) (x : Site N) (f : Probe) :=
  (∫ U, w U * (located x f).w U ∂prior N) / mass N w

lemma hit_flag (w : Field N → ℝ) (x : Site N) (s : ℝ) (d : Axis) :
    hit w x (flag d s) = probability w (x,d) s := by
  have a : addr x 0 = x := zero_add _
  have b (U : Field N) : (located x (flag d s)).w U = (badFace s (x,d)).w U := by
    simp only [located,flag,plate_input,face_slide,a,badFace,Test.restrict,Test.sure]
    split <;> simp_all
  simp only [hit,b,at_face,probability,mass]

lemma hit_le (x : Site N) (h : Integrable w (prior N)) (p : ∀ U, 0 ≤ w U) (r : ℕ) (f : Probe) :
    hit w x (reflected r f) ≤ hit w x f := by
  refine div_le_div_of_nonneg_right (integral_mono ((located x _).weight h)
    ((located x _).weight h) ?_) (integral_nonneg p)
  exact fun U => mul_le_mul_of_nonneg_left ((dominated _ _).trans
    ((dominated _ _).trans (dominated _ _))) (p U)

end YMCS.Marked.Shell
end
