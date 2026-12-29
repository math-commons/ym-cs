import StripSigns
/-!
# The same uniform response bound along all bounded real changes of coupling
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}
open Torus.ObservationGrid
variable {ι : Type} {lmt : Filter ι} {W M : ι → Shape} {b₀ : ι → ℝ} {L H K : Period}
variable {a₀ a₁ u v : ι → ℕ} {x : ℝ}
open Seam (tilt velocity mixed residual attenuation)

def Packets (N : Shape) (m : ℕ) := {A : History N // (dates A).card ≤ m}

instance (N : Shape) (m : ℕ) : Nonempty (Packets N m) :=
  ⟨⟨[],by simp [dates]⟩⟩

theorem history_speed (q : Family lmt W b₀ L) (k : ℤ) (m : ℕ) (p : 0 ≤ C) (a : 0 < δ) :
    ∀ᶠ i in lmt, ∀ x : ℝ, |x| ≤ C → 0 < tilt (W i) (b₀ i) x ∧
      ∀ A : Packets (W i) m, ‖velocity (b₀ i) k (Seam.witness A.val) x‖ ≤ δ := by
  have h : ∀ᶠ i in lmt, ∀ u : {x : ℝ // |x| ≤ C}, ∀ A : History (W i), (dates A).card ≤ m →
      ‖Seam.probe (tilt (W i) (b₀ i) u) k (Seam.witness A)
        (Seam.total (W i) (tilt (W i) (b₀ i) u) k)‖ < δ/2 := by
    refine Seam.uniformize (fun _ => ⟨⟨0,by simpa using p⟩⟩) ?_
    intro u
    exact uniform (Seam.moving q (u:=fun j => u j) (fun j => (u j).property)) k m (half_pos a)
  filter_upwards [q.good,q.large.eventually (eventually_ge_atTop (2*C)),h] with i t v w x s
  have r := Seam.tilt_bounds t.2.pos v s
  refine ⟨r.1,fun A => ?_⟩
  rw [velocity,_root_.norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul r.2 (w ⟨x,s⟩ A.val A.property).le (norm_nonneg _) two_pos.le).trans_eq (by ring)

theorem stable (q : Family lmt W b₀ L) (k : ℤ) (m : ℕ) (p : 0 ≤ C) (a : 0 < δ) :
    ∀ᶠ i in lmt, ∀ x y : ℝ, |x| ≤ C → |y| ≤ C → ∀ A : Packets (W i) m,
      ‖expectation (tilt (W i) (b₀ i) x) k (Layer.eval A.val) -
        expectation (tilt (W i) (b₀ i) y) k (Layer.eval A.val)‖ ≤ δ * |x-y| := by
  filter_upwards [history_speed q k m p a] with i u x y v w A
  let g := fun t : ℝ => expectation (tilt (W i) (b₀ i) t) k (Seam.witness A.val)
  have h (t : ℝ) (e : t ∈ Set.Icc (-C) C) :
      HasDerivWithinAt g (velocity (b₀ i) k (Seam.witness A.val) t) (Set.Icc (-C) C) t :=
    (Seam.speed (Seam.witness A.val) k (u t (abs_le.mpr e)).1).hasDerivWithinAt
  have z := (convex_Icc (-C) C).norm_image_sub_le_of_norm_hasDerivWithin_le h
    (fun t e => (u t (abs_le.mpr e)).2 A)
    (show y ∈ Set.Icc (-C) C from abs_le.mp w) (show x ∈ Set.Icc (-C) C from abs_le.mp v)
  rw [Real.norm_eq_abs] at z
  exact z

#print axioms history_speed
#print axioms stable

end YMCS.Marked.FiniteLevel.Flow.Strips
