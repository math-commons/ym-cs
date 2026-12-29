import LevelProjectedTrail
/-!
# Coherent retained shapes and exact projections give the unrestricted observed limits
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}
open MeasureTheory SiteCut.Positive
variable {M : Shape} {n : ℕ} {β y : ℝ} {S : Set (Field N)}


variable {g : Grid A δ k l.val} {r σ : ℝ}

def Present (f : Family B l k) (r : ℝ) (s : Shape3) (b : Boxes s) :=
  ∀ᶠ j : ℕ in atTop, ∃ J : ℕ → Laws (site B s j), Thermal.Coherent J ∧
    ∀ᶠ n : ℕ in atTop, Nonempty (Passage B l k j n s (f.data s b (n+j)).chain r (J n))

theorem Ready.profiles (h : Ready g r σ)
    {f : Family g.scheme l k} (rate : f.rate = speed g σ)
    {b : Boxes s} (obs : Present f r s b) :
    f.profiles s b := by
  apply obs.mono
  rintro j ⟨J,c,v⟩
  refine ⟨J,c,v.mono ?_⟩
  rintro n ⟨p⟩
  let a := f.data s b (n+j)
  apply h.trail (face_boxes b) p
  · change a.C * a.rate 0 = _
    rw [a.speed _ (Nat.zero_le _),Nat.sub_zero,rate]
    exact speed_initial g _ _
  intro i u
  have t : i ≤ n+j := by omega
  exact mul_nonneg (zero_le_one.trans a.route.one)
    (le_trans (by norm_num : (0:ℝ) ≤ 4) (a.route.large i t))

theorem Ready.observations (h : Ready g r σ)
    {f : Family g.scheme l k} (rate : f.rate = speed g σ)
    {b : Boxes s} (obs : Present f r s b) :
    Observations g.scheme l k s :=
  f.all b (h.profiles rate obs) g.level

#print axioms Ready.profiles
#print axioms Ready.observations

end YMCS.Level
