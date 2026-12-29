import CylinderBounds

/-!
# One fixed box bounds the reflected norm at every later time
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

lemma positive_rp (A B : Beam) (l : ℕ) (h : Fits P n) (q : 0 < n)
    (i : Clear (pair P P) (cell (length n) A.size B.size)) :
    0 ≤ rp l A.size B.size P (length n) := by
  haveI := BoxControl.fine_live
  refine ge_of_tendsto (norm_limit A B (arm q) l P i) ?_
  filter_upwards [h.margin q A B] with w a
  exact (sq_nonneg _).trans (mean_sq (held w) _ _ _
    (early_pack (LengthChange.count (A.len w) (B.len w) _ _) a base_front w l P.labels))

theorem Cooling.envelope (h : Cooling Z₀ A.size B.size z d μ C)
    (j : Replicas.Profile l Z₀) (p : 0 < d) (v : 0 < μ) (w : Forward A.size B.size P) :
    ∃ H, 0 ≤ H ∧ ∀ᶠ T : ℝ in atTop, rp l A.size B.size P T ≤ H := by
  have b := (w.pair w).clear A.pos B.pos
  obtain ⟨n,q,g,i,k⟩ := ((eventually_gt_atTop 0).and
    (w.fits.and ((length_top.eventually b).and (h.pad p v)))).exists
  have a := positive_rp A B l g q i
  refine ⟨(3*(d:ℝ))^2 * rp l A.size B.size P (length n),by positivity,?_⟩
  filter_upwards [b,eventually_ge_atTop (2*length n)] with t x y
  let u := t - length n
  have e : length n + u = t := add_sub_cancel _ _
  have l₁ : length n ≤ u := by unfold u;linarith only [y]
  rw [← e] at x ⊢
  exact (norm_error j A B g q ((BoxControl.positive q).trans_le l₁) i x).trans
    (mul_le_mul_of_nonneg_right (k u l₁) a)

#print axioms positive_rp
#print axioms Cooling.envelope

end YMCS.Marked.InfiniteBox.Cylinder
