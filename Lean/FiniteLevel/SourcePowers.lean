import SourceCauchy
/-!
# A factorial bound for powers of total energy on an arbitrary subset
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}
open Torus.WilsonLoop.Time.Ribbon Layer
namespace Perturb
variable {D c r : ℝ} {u : C(ℝ,ℂ)} {S : Finset (Place N)} {z : ℂ}

lemma raw_power (β : ℝ) (k : ℤ) (L : List (Layer N 2)) (S : Finset (Place N)) (m : ℕ) :
    iteratedDeriv m (reading β k L S) 0 =
      expectation β k (fun U => Layer.eval L U * ↑((∑ e ∈ S, mark true e U)^m)) := by
  rw [sequence,weighted,pairing_apply]
  refine congrArg (expectation β k) (funext fun U => ?_)
  simp [ContinuousMap.pow_apply,total_apply,sumField]

theorem powers (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Funded N β k D c) (S : Finset (Place N)) (L : List (Layer N 2)) (m : ℕ) :
    ‖expectation β k (fun U => Layer.eval L U * ↑((∑ e ∈ S, mark true e U)^m))‖ ≤
      m.factorial * (4/3:ℝ) / radius β c S.card ^ m := by
  rw [← raw_power]
  exact cauchy (radius_pos (by linarith) _ _) m (fun z _ => entire β k L S z)
    (fun _ h => bounded d b p w h L)

theorem all_powers (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Funded N β k D c) (L : List (Layer N 2)) (m : ℕ) :
    ‖expectation β k (fun U => Layer.eval L U * ↑((energy U)^m))‖ ≤
      m.factorial * (4/3:ℝ) / radius β c (Fintype.card (Place N)) ^ m := by
  simpa only [card_univ,sum_mark] using powers d b p w univ L m

#print axioms raw_power
#print axioms powers
#print axioms all_powers

end Perturb

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
