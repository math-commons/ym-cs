import BulkUniform
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f : Period → ℝ} {x : ℝ} {M : Shape}

def massVol (L : Period) := L 2*L 0*L 1
def walls (L : Period) := L 0*L 1+L 2*L 1+L 2*L 0
def sides (x : ℝ) (M : Shape) : Period := fun j => x*(M j).val

lemma mass_eq (x : ℝ) (M : Shape) :
    massVol (sides x M) = x^3*Vacuum.Forest.count M := by
  simp only [massVol,sides,count_three]
  ring

lemma walls_eq (x : ℝ) (M : Shape) :
    walls (sides x M) = x^2*area M := by
  simp only [walls,sides,area,reciprocal,count_three]
  field_simp

lemma vol_limit (a : ℕ → ℝ) (L : Period) :
    Tendsto (fun i : ℕ × Shape => massVol (sides (a i.1) i.2)) (boxes a L) (𝓝 (massVol L)) := by
  have t := tendsto_pi_nhds.mp (global_size a L).snd_nhds
  exact ((t 2).mul (t 0)).mul (t 1)

lemma wall_limit (a : ℕ → ℝ) (L : Period) :
    Tendsto (fun i : ℕ × Shape => walls (sides (a i.1) i.2)) (boxes a L) (𝓝 (walls L)) := by
  have t := tendsto_pi_nhds.mp (global_size a L).snd_nhds
  exact (((t 0).mul (t 1)).add ((t 2).mul (t 1))).add ((t 2).mul (t 0))

end
end YMCS.Torus.ObservationGrid
