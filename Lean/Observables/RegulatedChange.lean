import RegulatedNorm

/-!
# The same short reflected norm controls every longer cutoff period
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
open Five.Exterior.Slab.AlongTime (residual residual_anti residual_nn)
variable {β ε δ z : ℝ} {sp : Spectrum (Stress.rect Z₀)}
variable {N₀ : Mesh 1 → ℕ} {Y₀ : ℕ → ℝ}
variable {J : Coordinates m}

def rawAt (l : ℕ) (A B : Beam) (P : Plan m) (J : Coordinates m) (w : Mesh 1) (t : ℕ) :=
  Torus.moment w.a (beta 1 w.a) l w.ref P.labels
    (lattice (dim t (A.len w) (B.len w)) J w)

lemma Fits.reuse (h : Fits P n) (k : Tracks P J) (q : 0 < n) (A B : Beam) :
    ∀ᶠ w in BoxControl.fine, ∀ s, cut w n ≤ s → ∀ j, LengthChange.Match
      (lattice (box A B (arm q) w) J w j)
      (lattice (rect (A.len w) (B.len w) (cut w n) s) J w j) := by
  have t := eventually_all.mpr fun j => tracked_time k q j (h j).1 (h j).2
  filter_upwards [t] with w e
  intro s i j
  exact ⟨rfl,rfl,Int.ofNat_inj.mp (((e j) (A.len w) (B.len w) _ le_rfl).trans
    ((e j) _ _ _ i).symm)⟩

lemma Fits.arbitrary (h : Fits P n) (k : Tracks P J) (q : 0 < n) (A B : Beam) (l : ℕ) :
    ∀ᶠ w in BoxControl.fine, ∀ t, BoxControl.full w n ≤ t →
      dist (rawAt l A B P J w t) (placed (rectangle (arm q) A B) l P J w)^2 ≤
        |trackedNorm (rectangle (arm q) A B) l P J w| *
          (countAt l A B w (BoxControl.full w n) / countAt l A B w t - 1) := by
  have m : ∀ᶠ w in BoxControl.fine, ∀ j,
      SiteRegularity.margin (cut w n) 2 (lattice (box A B (arm q) w) J w j) :=
    eventually_all.mpr fun j => tracked_margin k q j (h j).1 (h j).2
  filter_upwards [m,h.reuse k q A B] with w a b
  intro t u
  let s := t - (cut w n+2)
  have j : cut w n ≤ s := by unfold BoxControl.full LengthChange.side at u;unfold s;omega
  have r : t = side (cut w n) s := by
    unfold BoxControl.full LengthChange.side at u
    unfold LengthChange.side s
    omega
  rw [r,dist_eq_norm]
  refine (time_change (b s j) a w l P).trans ?_
  exact mul_le_mul (le_abs_self _) (pop_bound (held w) l (A.len w) (B.len w) j)
    (Padding.price_positive (held w) ..) (abs_nonneg _)

#print axioms Fits.reuse
#print axioms Fits.arbitrary

end YMCS.Marked.InfiniteBox.Cylinder
