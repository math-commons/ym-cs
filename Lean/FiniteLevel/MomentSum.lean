import MomentCells
/-!
# The two signed partition readings split exactly over the same Wilson probes
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice
open Plane CapSignal SiteCut.MomentCap
open Torus.WilsonLoop (Spatial)
variable {n m j l r k : ℕ}


variable {N : Shape}

lemma integrate_cells (C : Fin k → Spatial N) (f : Links N → ℝ) (c : Continuous f) :
    ∑ S ∈ (univ : Finset (Fin k)).powerset,
      (∫ X, cell C S X * f X ∂sides N) = ∫ X, f X ∂sides N := by
  have cost (S) : Integrable (fun X => cell C S X * f X) (sides N) :=
    ((cell_cont C S).mul c).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_finsetSum _ (fun S _ => cost S)]
  simp only [← Finset.sum_mul, partition,one_mul]

lemma totals (l n m j : ℕ) :
    (∫ x, shortWall n m j l x ∂sides (spatial n m j)) = CapSignal.part (regularGrid m) l n 1 j ∧
    (∫ x, longWall n m j l x ∂sides (spatial n m j)) = CapSignal.part (regularGrid m) l n 2 j := by
  obtain ⟨I,f,d,b,H,h,_⟩ := unpaired (filled (Row (spatial n m j))) l
  simp_rw [short_diag n m j h,long_diag n m j h,first_reading n m j h,second_reading n m j h]
  exact ⟨rfl,rfl⟩

def excess (l r : ℕ) (C : Fin k → Spatial (spatial n m j)) (S : Finset (Fin k)) :=
  (longProbe n m j l (fun X => (cell C S X : ℂ))).re -
    (1/ThinDisk.testPrice r)*CapSignal.part (regularGrid m) l n 1 j *
      (shortProbe n m j l (fun X => (cell C S X : ℂ))).re

lemma total_excess (l r : ℕ) (C : Fin k → Spatial (spatial n m j)) :
    ∑ S ∈ (univ : Finset (Fin k)).powerset, excess (n:=n) (m:=m) (j:=j) l r C S =
      CapSignal.part (regularGrid m) l n 2 j -
      (1/ThinDisk.testPrice r)*CapSignal.part (regularGrid m) l n 1 j ^ 2 := by
  have c : Continuous (shortWall n m j l) :=
    Complex.continuous_re.comp (fixed_cont (first_count n m j) l _ _)
  have d : Continuous (longWall n m j l) :=
    Complex.continuous_re.comp (fixed_cont (second_count n m j) l _ _)
  have eq (S : Finset (Fin k)) : excess (n:=n) (m:=m) (j:=j) l r C S =
      (∫ X, cell C S X * longWall n m j l X ∂sides (spatial n m j)) -
        (1/ThinDisk.testPrice r)*CapSignal.part (regularGrid m) l n 1 j *
          (∫ X, cell C S X * shortWall n m j l X ∂sides (spatial n m j)) := by
    erw [excess,shortProbe,longProbe,probe_real _ _ _ _ (cell_cont C S),
      probe_real (second_count n m j) _ _ _ (cell_cont C S),Complex.ofReal_re,Complex.ofReal_re]
    rfl
  simp_rw [eq]
  rw [sum_sub_distrib,← mul_sum,integrate_cells C _ c,integrate_cells C _ d,
    (totals l n m j).1,(totals l n m j).2,sq,mul_assoc]

#print axioms integrate_cells
#print axioms totals
#print axioms total_excess

end YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
