import PlateauPolynomial
/-!
# Eventual positivity of all the signed integrals in the test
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
variable {a b c : ℕ}

open SiteCut LocalDet Vacuum.Forest SiteCut.MomentCap

def whole (A : Schedule) (l j : ℕ) : Logs := fun s =>
  (Torus.Z (A.lattice s j) (A.coupling j) l).re

def cut (A : Schedule) (l j : ℕ) : Logs := fun s =>
  (capped (A.lattice s j) (A.coupling j) l (ramp (radiusAt 8 (A.coupling j)))).re

lemma whole_positive (A : Schedule) (l : ℕ) (s : Shape3) :
    ∀ᶠ j in atTop, 0 < whole A l j s := by
  filter_upwards [A.coupling_top.eventually (eventually_ge_atTop 0)] with j b
  exact (strict_trace _ b l).2

lemma cut_positive (B : Schedule) (a : Even B.H) (l : ℕ) (s : Shape3) :
    ∀ᶠ j in atTop, 0 < cut B l j s := by
  have h := B.refinement a s
  obtain ⟨D,p⟩ := prices (show (0:ℝ) < 1 by norm_num)
  obtain ⟨C,v⟩ := h.size
  have y : Tendsto (fun j => value (B.lattice s j) (B.coupling j) l
      (ramp (radiusAt 8 (B.coupling j)))) atTop (𝓝 1) := by
    refine SiteCut.approach (r:=fun j => radiusAt 8 (B.coupling j)) p h.even h.grows
      ((request_top 0).comp h.grows) ?_ ?_
    · filter_upwards [v,h.grows.eventually (payment (by decide : 0 ≤ 8) l D C)] with j b d
      exact d _ b
    filter_upwards [h.grows.eventually (eventually_gt_atTop 1)] with j u
    exact ramp_bad (radius_pos 8 u)
  have w : Tendsto (fun j => (value (B.lattice s j) (B.coupling j) l
      (ramp (radiusAt 8 (B.coupling j)))).re) atTop (𝓝 1) :=
    (Complex.continuous_re.tendsto _).comp y
  filter_upwards [B.coupling_top.eventually (eventually_ge_atTop 0),
    w.eventually (lt_mem_nhds zero_lt_one)] with j b u
  rw [value_re _ b] at u
  have q := (strict_trace (B.lattice s j) b l).2
  simpa only [cut,zero_mul] using (lt_div_iff₀ q).mp u

#print axioms whole_positive
#print axioms cut_positive
end YMCS.Marked.FiniteLevel.Plateau
