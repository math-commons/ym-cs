import ForwardSegment
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open YMCS.TreeQuotient (segment rev)

lemma mul_dist (a b c d : SU) :
    op.d (a*b) (c*d) ≤ op.d a c + op.d b d := by
  refine (op.triangle _ (c*b) _).trans_eq ?_
  rw [op.left,op.right]

theorem face_change {U V : Field M} (m : ∀ e, op.d (V e) (U e) ≤ s)
    (x : Site M) (i j : Axis) :
    op.d (face V x i j) 1 ≤ op.d (face U x i j) 1 + 4*s := by
  let a (F : Field M) (p q : Axis) := F (x,p) * F (step x p,q)
  have y (F : Field M) : op.d (face F x i j) 1 = op.d (a F i j) (a F j i) :=
    (forward_face F x i j).symm
  have d (p q : Axis) : op.d (a V p q) (a U p q) ≤ s+s :=
    (mul_dist _ _ _ _).trans (add_le_add (m _) (m _))
  rw [y,y]
  have e : op.d (a U j i) (a V j i) = op.d (a V j i) (a U j i) := norm_sub_rev _ _
  exact (op.triangle _ (a U i j) _).trans
    (by linarith only [d i j,d j i,e,op.triangle (a U i j) (a U j i) (a V j i)])

def mismatchLimit (l : ℕ+) (r ρ : ℝ) := √(2*ρ)+2*legPrice l r
def coarseLimit (l : ℕ+) (r ρ : ℝ) :=
  (4*(l.val:ℝ))^2 * √(2*r) + 4*mismatchLimit l r ρ

variable {U : Field (fine l M)} {V : Field M}

def LowNoise (U : Field (fine l M)) (V : Field M) (ρ : ℝ) :=
  ∀ e, defect ((V*(Vacuum.predict l M U)⁻¹) e) ≤ ρ

theorem LowNoise.straight (h : LowNoise U V ρ) (f : flat r U) (e : Site M × Axis) :
    op.d (V e) (Forest.straight l M U e) ≤ mismatchLimit l r ρ := by
  let g := Vacuum.predict l M U e
  refine (op.triangle _ g _).trans (add_le_add ?_ (prediction_segment U f e))
  rw [← op.right g⁻¹,mul_inv_cancel]
  change ‖(V e*g⁻¹).val-1‖ ≤ _
  have p := h e
  refine (le_sqrt (norm_nonneg _) (by linarith only [p,db ((V*(Vacuum.predict l M U)⁻¹) e)])).mpr ?_
  rw [wilson_norm]
  exact mul_le_mul_of_nonneg_left p (by norm_num)

theorem LowNoise.coarse (h : LowNoise U V ρ) (f : flat r U) :
    flat ((coarseLimit l r ρ)^2/2) V := by
  intro x i j
  have t := (face_change (h.straight f) x i j).trans
    (add_le_add (straight_face U f x i j) le_rfl)
  change ‖(face V x i j).val-1‖ ≤ coarseLimit l r ρ at t
  have q := pow_le_pow_left₀ (norm_nonneg _) t 2
  rw [wilson_norm] at q
  unfold defect
  linarith only [q]

end
end YMCS.Torus.Vacuum.Forest
