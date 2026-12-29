import WilsonSpaceTorusDense
/-!
# The induced pseudometric of real thermal states is continuous in the tests
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Point → E} (r : Represents (shelf R) u.positive u.time φ)


def responseDist (R : Responses) (p : ℕ) (t : ℝ) (f g : Window) :=
  Real.sqrt ((R p p f f t).re + (R p p g g t).re - 2 * (R p p f g t).re)

@[simp]
lemma responseDist_refl (R : Responses) (p : ℕ) (t : ℝ) (f : Window) :
    responseDist R p t f f = 0 := by
  simp [responseDist,two_mul]

include u

lemma TorusLimit.distance_cont (p : ℕ) (d : t ∈ Set.Ioo (0:ℝ) 1) :
    Continuous (fun x : Window × Window => responseDist R p t x.1 x.2) := by
  have h := u.continuous_tests p p d
  have a := Complex.continuous_re.comp (h.comp (show Continuous (fun y : Window × Window => (y.1,y.1)) by fun_prop))
  have b := Complex.continuous_re.comp (h.comp (show Continuous (fun y : Window × Window => (y.2,y.2)) by fun_prop))
  exact ((a.add b).sub ((continuous_const (y:=(2:ℝ))).mul (Complex.continuous_re.comp h))).sqrt

include r

theorem stock_dist (p i j : ℕ) (d : t ∈ Set.Ioo (0:ℝ) 1) :
    dist (packet φ (Nat.pair p i) t) (packet φ (Nat.pair p j) t) =
      responseDist R p t (windows i) (windows j) := by
  have h := r.delta_eq (Nat.pair p i) (Nat.pair p j) d
  rw [delta,shelf_label,shelf_label,shelf_label] at h
  rw [responseDist,h,Real.sqrt_sq (norm_nonneg _),dist_eq_norm]

#print axioms responseDist_refl
#print axioms TorusLimit.distance_cont
#print axioms stock_dist
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
