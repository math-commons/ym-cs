import LoopAlgebra
/-!
# Rectangles, winding paths and the Wilson action on the torus
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

def forward (i : Axis) (n : ℕ) : List Dir := List.replicate n (i,false)

lemma forward_shift (U : Field N) (i : Axis) (n : ℕ) :
    ((forward i n).map (links U).shift).sum = n • Pi.single i 1 := by
  simp [forward,links,List.sum_replicate]

def wind (x : Site N) (i : Axis) : Contour N where
  point := x
  word := forward i (N i).val
  closed := by
    rw [Links.endAt,forward_shift]
    suffices (N i).val • (Pi.single i 1 : Site N) = 0 by rw [this,add_zero]
    funext j
    by_cases e : i = j
    · subst j
      simp [nsmul_eq_mul]
    simp [Pi.single_eq_of_ne (Ne.symm e)]

def rectangle (x : Site N) (i j : Axis) (a b : ℕ) : Contour N where
  point := x
  word := forward i a ++ forward j b ++
    List.replicate a (i,true) ++ List.replicate b (j,true)
  closed := by
    simp [Links.endAt,forward,links,List.sum_replicate]

def plaquette (x : Site N) (i j : Axis) := rectangle x i j 1 1

lemma plaquette_hol (x : Site N) (i j : Axis) (U : Field N) :
    (plaquette x i j).hol U = face U x i j :=
  MeanSeries.loop_value U x i j

theorem energy_eq (U : Field N) :
    energy U = ∑ x : Site N, ∑ i : Axis, (1 - ((plaquette x (i+1) (i+2)).value U).re) := by
  simp_rw [Contour.half,plaquette_hol]
  rfl

lemma gauge_product (U : Field N) (g : Frames N) {m : ℕ} (C : Fin m → Contour N) :
    ∏ j, (C j).value (rotate g U) = ∏ j, (C j).value U := by
  simp_rw [Contour.gauge]

#print axioms forward_shift
#print axioms plaquette_hol
#print axioms energy_eq
#print axioms gauge_product

end YMCS.Torus.WilsonLoop
