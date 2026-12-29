import WilsonMixedData
/-!
# One common early date for two independently rounded interior lags
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {θ δ t s : ℝ} {I J : Type} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}

open Time YMCS.Marked
variable {N₁ : I → Shape} {b : I → ℝ} {C : ∀ i, ℕ → Spatial (N₁ i)}
    {p q : ℕ} {A : Type} [Fintype A] {G : ℝ → ℂ}


variable {m : ℕ}

structure EarlyPatch (t s : ℝ) (m : ℕ) : Prop where
  room : 0 < pad t
  front : 2*pad t < t
  back : t < 1-2*pad t
  early : s-t/2 ∈ Set.Ioo (0:ℝ) (1/2)
  small : |s-t| < pad t/m
  large : |(s-t/2+(s-t/2))-t| < pad t/m

lemma earlyPatch (u : t ∈ Set.Ioo (0:ℝ) 1)
    (v : 0 < m) (w : |s-t| < (pad t/m)/2) : EarlyPatch t s m := by
  obtain ⟨d,l,r⟩ := padding u
  have x : (1:ℝ) ≤ m := by exact_mod_cast v
  have a := div_le_self d.le x
  have c := abs_lt.mp w
  refine ⟨d,l,r,⟨by linarith,by linarith⟩,by linarith,?_⟩
  rw [abs_lt]
  constructor <;> linarith

lemma Ready.inside (p : Ready θ S v f) (a : Near S f x t)
    (h : t ∈ Set.Ioo (0:ℝ) (1/2)) :
    ∀ᶠ i in f, 0 ≤ x i ∧ x i + x i < S i := by
  have b : t+t ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [h.1],by linarith [h.2]⟩
  filter_upwards [p.allowed (a.plus a) b] with i k
  omega

theorem patch_price {X Y A B D M R : ℝ}
    (e : 0 ≤ Y) (d : Y ≤ M) (f : X ≤ Y*(A+B-D-D))
    (r : |D-A| ≤ R) (z : |B-A| ≤ R) :
    X ≤ M * (3*R) := by
  have y : 0 ≤ R := (abs_nonneg _).trans z
  have h := abs_le.mp r
  have u := abs_le.mp z
  exact f.trans ((mul_le_mul_of_nonneg_left (by linarith : A+B-D-D ≤ 3*R) e).trans
    (mul_le_mul_of_nonneg_right d (by positivity)))

#print axioms earlyPatch
#print axioms Ready.inside
#print axioms patch_price
end YMCS.Torus.WilsonLoop.Profile
