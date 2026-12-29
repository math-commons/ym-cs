import MomentCone
/-!
# Zeroth, first and second moments of the difference of the two pinned densities
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice
open Plane CapSignal SiteCut.MomentCap
open Torus.WilsonLoop (Spatial)
open ThinDisk
variable {n m j l r : ℕ}

def residual (l r n m j : ℕ) (X : Links (spatial n m j)) :=
  (1/testPrice r)*CapSignal.part (regularGrid m) l n 1 j * shortWall n m j l X -
    longWall n m j l X

def reading (l r n m j : ℕ) (f : Links (spatial n m j) → ℝ) :=
  ∫ X, f X * residual l r n m j X ∂sides (spatial n m j)

variable {f : Links (spatial n m j) → ℝ}

lemma residual_cont (l r n m j : ℕ) : Continuous (residual l r n m j) := by
  have s : Continuous (shortWall n m j l) :=
    Complex.continuous_re.comp (fixed_cont (first_count n m j) l _ _)
  have t : Continuous (longWall n m j l) :=
    Complex.continuous_re.comp (fixed_cont (second_count n m j) l _ _)
  exact (continuous_const.mul s).sub t

lemma reading_eq (l r : ℕ) (hf : Continuous f) :
    reading l r n m j f = (1/testPrice r)*CapSignal.part (regularGrid m) l n 1 j *
      (shortProbe n m j l (fun x => (f x : ℂ))).re -
      (longProbe n m j l (fun x => (f x : ℂ))).re := by
  have s : Continuous (shortWall n m j l) :=
    Complex.continuous_re.comp (fixed_cont (first_count n m j) l _ _)
  have t : Continuous (longWall n m j l) :=
    Complex.continuous_re.comp (fixed_cont (second_count n m j) l _ _)
  erw [shortProbe,longProbe,probe_real _ _ _ _ hf,
    probe_real (second_count n m j) _ _ _ hf,Complex.ofReal_re,Complex.ofReal_re]
  change _ = _ * (∫ X, f X * shortWall n m j l X ∂sides (spatial n m j)) -
    (∫ X, f X * longWall n m j l X ∂sides (spatial n m j))
  erw [← integral_const_mul, ← integral_sub
    ((continuous_const.mul (hf.mul s)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hf.mul t).integrable_of_hasCompactSupport (.of_compactSpace _))]
  unfold reading residual
  apply integral_congr_ae
  exact Eventually.of_forall fun X => by simp only [Pi.mul_apply]; ring

lemma reading_one (l r n m j : ℕ) : reading l r n m j (fun _ => 1) =
    (1/testPrice r)*CapSignal.part (regularGrid m) l n 1 j ^ 2 -
    CapSignal.part (regularGrid m) l n 2 j := by
  have s : Continuous (shortWall n m j l) :=
    Complex.continuous_re.comp (fixed_cont (first_count n m j) l _ _)
  have t : Continuous (longWall n m j l) :=
    Complex.continuous_re.comp (fixed_cont (second_count n m j) l _ _)
  simp only [reading,residual,one_mul]
  erw [integral_sub ((continuous_const.mul s).integrable_of_hasCompactSupport (.of_compactSpace _))
    (t.integrable_of_hasCompactSupport (.of_compactSpace _)),integral_const_mul,
    (totals l n m j).1,(totals l n m j).2,sq,mul_assoc]

lemma reading_poly (l r : ℕ) (hf : Continuous f) (x y z : ℝ) :
    reading l r n m j (fun X => x + y*f X + z*(f X)^2) =
    x*reading l r n m j (fun _ => 1) + y*reading l r n m j f +
    z*reading l r n m j (fun X => (f X)^2) := by
  have a := residual_cont l r n m j
  have b := hf.mul a
  have c := (hf.pow 2).mul a
  simp only [reading,one_mul]
  erw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((continuous_const.mul a).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_const.mul b).integrable_of_hasCompactSupport (.of_compactSpace _)),
    ← integral_add (((continuous_const.mul a).add (continuous_const.mul b)).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ((continuous_const.mul c).integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_congr_ae
  exact Eventually.of_forall fun X => by simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply]; ring

#print axioms residual_cont
#print axioms reading_eq
#print axioms reading_one
#print axioms reading_poly

end YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
