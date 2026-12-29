import PriceChoice
import PriceIdentify
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

def cell (t x y : ℝ) : Period := ![x,y,t]

lemma cell_live (u : 0 < t) (p : 0 < x) (q : 0 < y) : cell t x y ∈ sizes := by
  intro j
  fin_cases j
  · exact p
  · exact q
  · exact u

lemma round_side (p : ∀ i, 0 < a i) (v : Tendsto a atTop (𝓝[>] 0)) (u : 0 < t) :
    Tendsto (fun i => a i*(roundSize t (a i)).val) atTop (𝓝 t) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun i => t+a i) atTop (𝓝 t) by
      simpa using (tendsto_nhdsWithin_iff.mp v).1.const_add t)
    (fun i => (rounded u (p i)).1) (fun i => (rounded u (p i)).2)

def raster (t x y : ℝ) (a : ℕ → ℝ) (m : ℕ) (i : ℕ) :=
  dim (m*(roundSize t (a i)).val) (roundSize x (a i)).val (roundSize y (a i)).val

lemma raster_eq {s : ℝ} (e : 0 < m) (i : ℕ) :
    sides s (raster t x y a m i) = cell (m*(s*(roundSize t (a i)).val))
      (s*(roundSize x (a i)).val) (s*(roundSize y (a i)).val) := by
  funext j
  unfold sides raster dim cell
  fin_cases j <;> simp [length_val, Nat.mul_pos e, PNat.pos]
  ring

end
end YMCS.Torus.ObservationGrid
