import PriceCriterion
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

def meshOf (L : Period) (x : ℝ) : Shape := fun j => roundSize (L j) x

lemma mesh_read (v : Tendsto a atTop (𝓝[>] 0)) (p : ∀ i, 0 < a i) (h : L ∈ sizes) :
    Tendsto (fun i => (i,meshOf L (a i))) atTop (boxes a L) := by
  apply tendsto_comap_iff.mpr
  have e : Tendsto (fun i => sides (a i) (meshOf L (a i))) atTop (𝓝 L) :=
    tendsto_pi_nhds.mpr fun j => round_side p v (h j)
  exact (tendsto_nhdsWithin_iff.mp v).1.prodMk_nhds e

def probe (g : ℝ) (k : ℤ) (R : ℝ) (L : Period) (x : ℝ) :=
  let M := meshOf L x
  let N := meshOf (refPeriod R) x
  exp (log (Z M (beta g x) k).re -
    Vacuum.Forest.count M/Vacuum.Forest.count N*log (Z N (beta g x) k).re)

lemma volume_formula (L : Period) : massVol L = ∏ i, L i := by
  rw [massVol,show (∏ i, L i) = L 0*L 1*L 2 by simp [Axis,Fin.prod_univ_three]]
  ring

lemma probe_formula (w : ℕ → ℝ) (g : ℝ) (k : ℤ) (R : ℝ) (L : Period)
    (p : ∀ i, 0 < a i) (i : ℕ) :
    probe g k R L (a i) =
      exp (delivered a w g k (i,meshOf L (a i)) -
        massVol (sides (a i) (meshOf L (a i)))/massVol (sides (a i) (meshOf (refPeriod R) (a i))) *
          delivered a w g k (i,meshOf (refPeriod R) (a i))) := by
  have z := p i
  simp only [probe,delivered,normalized,mass_eq,mul_div_mul_left _ _
    (by positivity : (a i)^3 ≠ 0)]
  have := Vacuum.Forest.count_pos (meshOf (refPeriod R) (a i))
  congr 1
  field_simp
  ring

end
end YMCS.Torus.ObservationGrid
