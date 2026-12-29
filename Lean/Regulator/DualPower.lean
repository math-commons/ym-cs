import DualLabels

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)

lemma power_mul {I : Type} (u : I → ℂ) (n m : I →₀ ℕ) :
    power u (n+m) = power u n * power u m :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

theorem both_power (u : Slot l M → ℂ) (v : J → ℂ) (n : Key l M J) :
    power (Sum.elim u v) n = power u (high n) * power v (low n) := by
  induction n using Finsupp.induction_linear with
  | zero =>
    have a : high (0 : Key l M J) = 0 := by
      ext; simp [high]
    have b : low (0 : Key l M J) = 0 := by
      ext; simp [low]
    simp [a,b,Occurrence.power]
  | add n m e f =>
    have a : high (n+m) = high n + high m := by
      ext; simp [high]
    have b : low (n+m) = low n + low m := by
      ext; simp [low]
    rw [a,b,power_mul,power_mul,power_mul,e,f]
    ring
  | single i n =>
    cases i with
    | inl x =>
      have a : high (Finsupp.single (.inl x) n : Key l M J) = Finsupp.single x n := by
        ext; simp [high,Finsupp.single_apply]
      have b : low (Finsupp.single (.inl x) n : Key l M J) = 0 := by
        ext; simp [low]
      simp [a,b,Occurrence.power,Finsupp.prod_single_index]
    | inr x =>
      have a : high (Finsupp.single (.inr x) n : Key l M J) = 0 := by
        ext; simp [high]
      have b : low (Finsupp.single (.inr x) n : Key l M J) = Finsupp.single x n := by
        ext; simp [low,Finsupp.single_apply]
      simp [a,b,Occurrence.power,Finsupp.prod_single_index]

end
end YMCS.Torus.Vacuum.Slice.TwoFields
