import CellAnnihilate
import CellDominates
import CellPowers
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

open WilsonSlice TimeCycle
open scoped Kronecker

namespace Plane
open Vacuum.Forest.Coupling
variable {N : Shape} {n j r : ℕ} {β : ℝ} {F : AllMat (Row N) → Mat J}

open Strip
variable [DecidableEq J] {b : J} {p : 0 ≤ β}
    {h : Amplifies (fun z => z^r) F} (q : Keeps (filled _) b F)
    (T : Gate (model p j h) I)

variable [DecidableEq I]

theorem compression :
    let A := (pureGate q T).heat (sides N)
    A * (T.heat (sides N) - A) * A = 0 := by
  intro A
  let R := pureGate q T
  apply mean_zero (R.integrable (μ := sides N) Mask.empty)
  intro x y
  simp only [Mask.empty,one_smul,Gate.sealed,core,chain,read_eq _ 0 (by decide : 0 < 1)]
  exact through _ _ _ _ _ (projected_heat q T (fst x) (fst y))

theorem compare_powers (n : ℕ) :
    (trace (((pureGate q T).heat (sides N))^n)).re ≤ (trace ((T.heat (sides N))^n)).re :=
  power_dominates (pureGate q T).positive T.positive (compression q T) n

theorem compare_traces (β : ℝ) (p : 0 ≤ β) (j r : ℕ) (N : Shape) :
    (∫ U : Field N, charge β j 0 U ∂prior N).re ≤
      (∫ U : Field N, charge β j r U ∂prior N).re := by
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (N 2).pos.ne'
  obtain ⟨J,f,d,b,F,h,q⟩ := unpaired (filled (Row N)) r
  obtain ⟨I,u,⟨T⟩⟩ := choose_gate (model (N := N) p j h)
  have t := compare_powers q T (n+1)
  rw [Gate.trace_powers,Gate.trace_powers] at t
  rw [charged e p j h,charged e p j (trivial N)]
  exact t

end Plane

end Bridge

end
end YMCS.Torus
