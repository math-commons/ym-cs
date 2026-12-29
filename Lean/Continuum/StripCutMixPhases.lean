import StripCutMixSample
/-! Four countable families of complex coefficient vectors detect simultaneous convergence of every matrix entry. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {U : FamilyTests α R L} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Table} {E : ℝ → Table}

def phase : ℕ → ℂ
  | 0 => 1
  | 1 => -1
  | 2 => Complex.I
  | _ => -Complex.I

def tests (n : ℕ) : Finset ℕ := {n.unpair.1,n.unpair.2.unpair.1}

def vector (n : ℕ) := plus n.unpair.1 n.unpair.2.unpair.1 (phase n.unpair.2.unpair.2)

def decode (f : ℕ → ℂ) (i j : ℕ) :=
  let u := fun a => f (Nat.pair i (Nat.pair j a))
  (u 0 - u 1 - Complex.I * (u 2 - u 3)) / 4

lemma decode_form (Z : Table) : decode (fun n => form (tests n) (vector n) Z) = Z := by
  funext i j
  simpa only [decode,tests,vector,Nat.unpair_pair,phase,extract] using polar Z i j

lemma decode_limit {B : ℕ → Table} {f : ℕ → ℂ}
    (v : ∀ n, Tendsto (fun m => form (tests n) (vector n) (B m)) atTop (𝓝 (f n))) (i j : ℕ) :
    Tendsto (fun m => B m i j) atTop (𝓝 (decode f i j)) := by
  let a := fun n => v (Nat.pair i (Nat.pair j n))
  have l := (((a 0).sub (a 1)).sub
    (((a 2).sub (a 3)).const_mul Complex.I)).div_const 4
  exact l.congr' (.of_forall fun m => congrFun (congrFun (decode_form (B m)) i) j)

def Outer (Z : ℕ → ℝ → Table) (φ : ℕ → ℕ) (E : ℝ → Table) :=
  ∀ (b : ℝ), 0 < b → ∀ i j, Tendsto (fun n => Z (φ n) b i j) atTop (𝓝 (E b i j))

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
