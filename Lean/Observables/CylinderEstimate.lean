import CylinderEnvelope

/-!
# Every later period is exponentially close to the anchor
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

def Anchors (f : ℝ → ℂ) (μ C : ℝ) :=
  ∀ᶠ n in atTop, ∀ t, length n ≤ t → dist (f t) (f (length n)) ≤ C*exp (-μ*length n)

theorem Cooling.anchors (h : Cooling Z₀ A.size B.size z d μ C)
    (j : Replicas.Profile l Z₀) (p : 0 < d) (v : 0 < μ) (b : 0 < C)
    (w : Forward A.size B.size P) :
    ∃ K, 0 ≤ K ∧ Anchors (torus l A.size B.size P) (μ/2) K := by
  obtain ⟨H,e,g⟩ := h.envelope j p v w
  obtain ⟨T,y⟩ := eventually_atTop.mp (w.1.clear A.pos B.pos)
  refine ⟨√(16*H*C),sqrt_nonneg _,?_⟩
  filter_upwards [w.fits,length_top.eventually g,length_top.eventually (h.price p v),
    length_top.eventually ((w.pair w).clear A.pos B.pos),
    length_top.eventually (eventually_ge_atTop T),eventually_gt_atTop 0] with n a k m i u q
  intro t r
  rcases r.eq_or_lt with r|r
  · rw [r,dist_self]
    positivity
  let s := t-length n
  have z : 0 < s := sub_pos.mpr r
  have o : length n+s=t := add_sub_cancel _ _
  have f := time_error j A B a q z i (y _ u) (y _ (by rw [o];exact u.trans r.le))
  rw [o] at f
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),sq (exp _),← exp_add,
    show -(μ/2)*length n+ -(μ/2)*length n = -μ*length n by ring]
  have d₀ := positive_rp A B l a q i
  have t' := (le_abs_self _).trans (m s z.le)
  rw [o] at t'
  exact f.trans (((mul_le_mul_of_nonneg_left t' d₀).trans (mul_le_mul_of_nonneg_right k (by positivity))).trans_eq (by ring))

#print axioms Cooling.anchors

end YMCS.Marked.InfiniteBox.Cylinder
