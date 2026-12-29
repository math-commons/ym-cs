import PeakLocalBoundary
/-!
# The periodic maximum radius is an admissible radial function
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}

def distSteps (o x : Site M) := univ.sup fun i => (x i - o i).valMinAbs.natAbs
def radius (h : ℝ) (o x : Site M) := (distSteps o x:ℝ)*h

lemma radius_base (h : ℝ) (o : Site M) : radius h o o = 0 := by
  simp [radius,distSteps]

lemma distSteps_le (o x : Site M) (i : Axis) :
    (x i - o i).valMinAbs.natAbs ≤ distSteps o x := le_sup (f:=fun j =>
      (x j - o j).valMinAbs.natAbs) (mem_univ i)

lemma one_cost {a₀ : ℕ} [NeZero a₀] : (1:ZMod a₀).valMinAbs.natAbs ≤ 1 := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  refine (min_le_left _ _).trans ?_
  rw [← Nat.cast_one (R:=ZMod a₀),ZMod.val_natCast]
  exact Nat.mod_le _ _

lemma distSteps_add (o x y : Site M) (e : ∀ i, (y i).valMinAbs.natAbs ≤ 1) :
    distSteps o (x+y) ≤ distSteps o x + 1 := by
  refine Finset.sup_le fun i _ => ?_
  rw [Pi.add_apply,add_sub_right_comm]
  exact ((ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)).trans
    (Nat.add_le_add (distSteps_le o x i) (e i))

theorem radius_radial (hh : 0 < h) (o : Site M) : Radial (radius h o) h := by
  constructor
  · intro x
    unfold radius
    positivity
  intro x i
  have d₀ (j : Axis) : (Prediction.d M i j).valMinAbs.natAbs ≤ 1 := by
    by_cases a : i = j
    · subst j
      simpa [Prediction.d] using (one_cost (a₀:=(M i).val))
    · simp [Prediction.d,a]
  have p : distSteps o (Torus.step x i) ≤ distSteps o x + 1 :=
    distSteps_add o x _ d₀
  have q₀ := distSteps_add o (x + Prediction.d M i) (-Prediction.d M i)
    (fun j => by rw [Pi.neg_apply,ZMod.natAbs_valMinAbs_neg]; exact d₀ j)
  rw [add_neg_cancel_right] at q₀
  change distSteps o x ≤ distSteps o (Torus.step x i) + 1 at q₀
  have a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p) hh.le
  have b := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q₀) hh.le
  push_cast at a b
  unfold radius
  exact abs_le.mpr ⟨by linarith only [b],by linarith only [a]⟩

#print axioms radius_base
#print axioms radius_radial

end YMCS.Peak.Lattice
