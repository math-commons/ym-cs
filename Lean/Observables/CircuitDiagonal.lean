import CircuitLocal

/-!
# One slowly diverging transverse step for finitely many spatial tests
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

def passes (G : ι → Mesh 1) (L : ι → ℕ) (k : ℕ) (f : ι → ℕ → ℂ)
    (w : ℂ) (i : ι) (n : ℕ) :=
  ∃ M : ℕ, (n:ℝ) ≤ (G i).a*M ∧ (2*k)*M ≤ L i ∧
    ∀ j : ℕ, 0 < j → j ≤ k → dist (f i (j*M)) w < 1/((n:ℝ)+1)

lemma diagonal {f : ι → ℕ → ℂ} {w : ℂ} (a : lengthens φ G L)
    (b : ∀ n, ∀ᶠ i in φ, passes G L k f w i n) :
    ∃ M, lengthens φ G M ∧ (∀ᶠ i in φ, (2*k)*M i ≤ L i) ∧
      ∀ j, 0 < j → j ≤ k → Tendsto (fun i => f i (j*M i)) φ (𝓝 w) := by
  let t (i : ι) := Nat.findGreatest (passes G L k f w i) ⌊(G i).a * L i⌋₊
  have g := tendsto_nat_floor_atTop.comp a
  have u : Tendsto t φ atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [g.eventually (eventually_ge_atTop n),b n] with i x y
    exact Nat.le_findGreatest x y
  have y : ∀ᶠ i in φ, passes G L k f w i (t i) :=
    (b 0).mono fun _ s => Nat.findGreatest_spec (Nat.zero_le _) s
  let M (i : ι) := if q : passes G L k f w i (t i) then q.choose else 0
  have e : ∀ᶠ i in φ, (t i:ℝ) ≤ (G i).a*M i ∧ (2*k)*M i ≤ L i ∧
      ∀ j : ℕ, 0 < j → j ≤ k → dist (f i (j*M i)) w < 1/((t i:ℝ)+1) := by
    filter_upwards [y] with i q
    simp only [M,dif_pos q]
    exact q.choose_spec
  have z := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp u
  refine ⟨M,tendsto_atTop_mono' φ (e.mono fun _ r => r.1) z,
    e.mono (fun _ r => r.2.1),?_⟩
  intro j x h
  rw [tendsto_iff_dist_tendsto_zero]
  have v : Tendsto (fun i => (t i:ℝ)+1) φ atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) z
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (e.mono fun _ r => (r.2.2 j x h).le) (v.const_div_atTop 1)

#print axioms diagonal

end YMCS.Marked.Corner.Circuit
