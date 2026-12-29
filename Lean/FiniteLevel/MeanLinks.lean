import MeanGeometry
/-!
# Spatial links on the full lattice valued in continuous functions on the wall
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Average
open LatticePaths Vacuum Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap
variable {N : Shape} {d : ℕ} {β : ℝ} {l : ℕ}


abbrev States (N : Shape) := C(Plane.Links N, SU)

def randomLinks (N : Shape) : Links (Site N) Dir (States N) where
  shift := (links (1:Field N)).shift
  rev := (links (1:Field N)).rev
  invol := (links (1:Field N)).invol
  distinct := (links (1:Field N)).distinct
  opposite := (links (1:Field N)).opposite
  U x a := ⟨fun X => (links (Spatial.fill X)).U x a,by
    have h := Spatial.fill_continuous (N:=N)
    rcases a with ⟨a,b⟩
    cases b <;> simp only [links,Bool.false_eq_true,if_false,if_true] <;> fun_prop⟩
  inverse x i := by
    ext X : 1
    exact (links (Spatial.fill X)).inverse x i

lemma evaluate (X : Plane.Links N) (x : Site N) (p : List Dir) :
    (randomLinks N).along x p X = (links (Spatial.fill X)).along x p := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih =>
    rw [Links.along,Links.along]
    change (links (Spatial.fill X)).U x i * ((randomLinks N).along (x+_) p X) = _
    rw [ih]
    rfl

lemma forward (μ : Measure (Plane.Links N)) [IsFiniteMeasure μ]
    (x : Site N) (i j : Axis) :
    ((randomLinks N).plaquette (metric μ) x (i,false) (j,false))^2 =
      ∫ X, ‖(face (Spatial.fill X) x i j).val-1‖^2 ∂μ := by
  rw [Links.plaquette,square]
  exact integral_congr_ae (Eventually.of_forall fun X =>
    congrArg (· ^ 2) (forward_face (Spatial.fill X) x i j))

lemma square_wall (X : Plane.Links N) (x : Site N) :
    face (Spatial.fill X) x 0 1 = (Spatial.box (x 0,x 1) 1 1).hol (Spatial.fill X) := by
  change _ = (plaquette (Plane.join (x 0,x 1) 0) 0 1).hol (Spatial.fill X)
  rw [plaquette_hol]
  simp [face,Spatial.fill,step,Plane.join]

lemma time_face (X : Plane.Links N) (x : Site N) (i : Axis) :
    ‖(face (Spatial.fill X) x i 2).val - 1‖ = 0 := by
  rw [← forward_face]
  change op.d (_ * _) (_ * _) = 0
  fin_cases i <;> simp [links, Spatial.fill, op]

#print axioms evaluate
#print axioms forward
#print axioms square_wall
#print axioms time_face

end YMCS.Torus.WilsonLoop.Average
