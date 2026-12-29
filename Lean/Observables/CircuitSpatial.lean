import CircuitDiagonal

/-!
# Fixed spatial displacements supply the transverse tests
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
open Torus Torus.ShortTrace Torus.ObservationGrid
open Torus.Bridge Chart
open Five.Exterior.Slab.AlongTime
open Five.Exterior.Counts
open Five.Exterior.Counts.Crossover (Scale count)
open InfiniteBox.Discrete (number)
open Clover (Domain bulkWeight)
open Freeze (With Supported)
open Stress (bareList bare_valid unitWeight)
variable {l d p k n m : ℕ} {σ B : ℝ}
variable {ι : Type} {φ : Filter ι} {V : Ultrafilter ι} {G : ι → Mesh 1}
variable {L U T X Y J K R S D M : ι → ℕ}
variable {F₀ G₀ : ι → Chart.Input → ℂ}

def Spatial (φ : Filter ι) (G : ι → Mesh 1) (f : ι → ℕ → ℂ) (w : ℂ) :=
  ∃ u : ℕ → ℂ, Tendsto u atTop (𝓝 w) ∧
    ∀ m : ℕ, 0 < m → ∀ M : ι → ℕ,
      Tendsto (fun i => (G i).a * M i) φ (𝓝 (m:ℝ)) →
      Tendsto (fun i => f i (M i)) φ (𝓝 (u m))

lemma Spatial.test {f : ι → ℕ → ℂ} {w : ℂ} (a : Spatial φ G f w)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (b : lengthens φ G L)
    (n : ℕ) : ∀ᶠ i in φ, passes G L k f w i n := by
  obtain ⟨u,t,h⟩ := a
  let ε := 1/((n:ℝ)+1)
  obtain ⟨N,q₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp t ε (by unfold ε; positivity))
  let m := n+N+1
  have x : n < m := by unfold m;omega
  have y (j : ℕ) (p : m ≤ j) := q₀ j (by unfold m at p;omega)
  let M := Stress.ticks (fun i => (G i).a) (m:ℝ)
  have r : Tendsto (fun i => (G i).a*M i) φ (𝓝 (m:ℝ)) :=
    Stress.ticks_limit (fun i => (G i).pos) v (by exact_mod_cast (show 0 < m by omega))
  have z (j : ℕ) : Tendsto (fun i => (G i).a*(↑(j*M i):ℝ)) φ (𝓝 ((↑(j*m)):ℝ)) := by
    push_cast
    simpa only [mul_left_comm (j:ℝ)] using r.const_mul (j:ℝ)
  have e : ∀ᶠ i in φ, ∀ j ∈ Set.Icc 1 k, dist (f i (j*M i)) w < ε := by
    refine (eventually_all_finite (Set.finite_Icc _ _)).mpr fun j q => ?_
    have p : 0 < j := q.1
    exact (h (j*m) (Nat.mul_pos p (by omega)) _ (z j)).eventually
      (Metric.isOpen_ball.mem_nhds (y (j*m) (Nat.le_mul_of_pos_left _ p)))
  filter_upwards [r.eventually (lt_mem_nhds (by exact_mod_cast x : (n:ℝ) < m)),
    (z (2*k)).eventually (gt_mem_nhds (lt_add_one ((↑(2*k*m)):ℝ))),
    (show Tendsto _ φ atTop from b).eventually (eventually_ge_atTop ((↑(2*k*m):ℝ)+1)),e] with i l₀ t₀ t₁ q
  refine ⟨M i,l₀.le,?_,fun j p s => q j ⟨p,s⟩⟩
  exact Nat.cast_le (α:=ℝ) |>.mp (le_of_mul_le_mul_left (t₀.le.trans t₁) (G i).pos)

#print axioms Spatial.test

end YMCS.Marked.Corner.Circuit
