import PriceTriple
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f : Period → ℝ} {x : ℝ} {M : Shape}

def roundSize (R x : ℝ) : ℕ+ := ⟨⌊R/x⌋₊+1,by omega⟩

lemma rounded (t : 0 < R) (p : 0 < x) :
    R ≤ x*(roundSize R x).val ∧ x*(roundSize R x).val ≤ R+x := by
  have z := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (R/x))
  have y := (le_div_iff₀ p).mp (Nat.floor_le (div_nonneg t.le p.le))
  change R ≤ x*((⌊R/x⌋₊+1:ℕ):ℝ) ∧ x*((⌊R/x⌋₊+1:ℕ):ℝ) ≤ R+x
  rw [Nat.cast_add,Nat.cast_one]
  constructor <;> linarith

def testCube (a : ℕ → ℝ) (R : ℝ) (i : ℕ) : ℕ × Shape :=
  (i,cube (roundSize R (a i)))

lemma round_limit (p : ∀ i, 0 < a i) (v : Tendsto a atTop (𝓝[>] 0)) (t : 0 < R) :
    Tendsto (testCube a R) atTop (boxes a (refPeriod R)) := by
  have h := (tendsto_nhdsWithin_iff.mp v).1
  apply tendsto_comap_iff.mpr
  refine h.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun i => R+a i) atTop (𝓝 R) by simpa using h.const_add R)
    (fun i => (rounded t (p i)).1) (fun i => (rounded t (p i)).2)

end
end YMCS.Torus.ObservationGrid
