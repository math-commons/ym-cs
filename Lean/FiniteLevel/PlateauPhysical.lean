import PlateauCriterion
/-!
# Passing the five-shape test at one physical size suffices for the thermal rank bound
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
open FiveBox FiveBox.CapSignal
variable {l : ℕ} {P : Period → ℝ} {A : Schedule}

lemma zoom_box (P : Period → ℝ) (R : ℝ) (n : ℕ) :
    zoom (Five.box P R) n = Five.box P (2^n*R) := by
  funext t x y
  have e (s : ℝ) : 2^n*s*R = s*(2^n*R) := by ring
  simp only [zoom,Five.box,e]

theorem Pass.physical (v : Pass (Five.box P R) r) (o : 0 < r)
    (a : Candidate 1 (l:ℤ) P) (p : 0 < R) :
    Stable (Stress.rect P) r := by
  have w := v.stable (unpriced one_pos a p) o
  rw [zoom_box] at w
  have q : 0 < 2^doublings r * R := by positivity
  obtain ⟨z,m,b,c,u⟩ := w
  obtain ⟨μ,j,h⟩ := u.fast b (unpriced one_pos a q)
  exact ⟨_,m,b,c,InfiniteBox.Cylinder.uniform_log
    (ThermalBound.resize q h) b (div_pos j q)⟩

theorem Pass.scalar (v : Pass (Five.box P R) r) (o : 0 < r)
    (a : Candidate 1 (l:ℤ) P) (p : 0 < R) (j : r ≤ n) : ThermalBound.Scalar l n := by
  obtain ⟨z,m,b,c,u⟩ := v.physical o a p
  exact (AlongTime.Window.standard_iff a).mp ⟨z,m,b,c.trans j,u⟩

lemma normalize_shift (F : Box) (r : ℕ) (z : ℝ) :
    normalize (Slab.shifted F z) r = normalize F r := by
  funext t x y
  unfold normalize offset Slab.shifted
  ring

#print axioms zoom_box
#print axioms Pass.physical
#print axioms Pass.scalar
#print axioms normalize_shift
end YMCS.Marked.FiniteLevel.Plateau
