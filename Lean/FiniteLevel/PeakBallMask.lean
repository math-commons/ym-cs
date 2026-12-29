import PeakBallVolume
/-!
# A radial mask localizes a gradient and a bounded force
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]
variable {z D₀ : ℝ} {u : Uniform M}

def mask (h : ℝ) (o : Site M) (R : ℝ) : Uniform M →ₗ[ℝ] Uniform M where
  toFun w x := ramp R (radius h o x) • w x
  map_add' w v := by funext x; rw [Pi.add_apply,Pi.add_apply,smul_add]
  map_smul' c w := by funext x; exact smul_comm (ramp R (radius h o x)) c (w x)

lemma mask_at (h R : ℝ) (o x : Site M) (w : Uniform M) :
    mask h o R w x = ramp R (radius h o x) • w x := rfl

lemma mask_one (hr : 0 < R) (a : radius h o x ≤ R) (w : Uniform M) :
    mask h o R w x = w x := by rw [mask_at,ramp_one hr a,one_smul]

lemma mask_zero (hr : 0 < R) (a : 2*R ≤ radius h o x) (w : Uniform M) :
    mask h o R w x = 0 := by rw [mask_at,ramp_zero hr a,zero_smul]

lemma masked (hh : 0 < h) (hr : h ≤ r) (a : r ≤ R) (d : R ≤ 61*r)
    (hb : 0 ≤ b) (f : ∀ x, radius h o x ≤ 2*R → ‖w x‖ ≤ b) :
    whole h (mask h o R w) ≤ 8000*r*√r*b := by
  have p := hh.trans_le (hr.trans a)
  refine whole_volume hh hr (R:=2*R) (o:=o) (by linarith) (by linarith) hb ?_
    (fun _ e => mask_zero p e.le w)
  intro x hx
  rw [mask_at,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ramp_small _ _)).trans (f x hx)

lemma mask_gradient (hh : 0 < h) (a : s+h ≤ R) (hr : 0 < R) (o : Site M)
    (i : Axis) (w : Uniform M) :
    localNorm h o s (jump (Prediction.d M i) w) ≤
      whole h (jump (Prediction.d M i) (mask h o R w)) := by
  apply local_global hh
  intro x hx
  have b := ((radius_radial hh o).forward_le hx i).trans a
  change radius h o (x+Prediction.d M i) ≤ R at b
  rw [jump,jump,mask_one hr b,mask_one hr (hx.trans (by linarith))]

#print axioms masked
#print axioms mask_gradient

end YMCS.Peak.Lattice
