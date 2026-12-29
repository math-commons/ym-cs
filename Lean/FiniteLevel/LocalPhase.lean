import LocalRatio
/-!
# Extract a limiting phase from the bounds on magnitudes alone
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox
open Finset
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
open SiteCut

namespace LocalPair
variable {l n m r : ℕ} {c : Free.Span} {P : Plan m}
variable {A : ℕ → Plan m} {H : ℕ → ℝ}

def scaled (l : ℕ) (c : Free.Span) (A : ℕ → Plan m) (H : ℕ → ℝ) (i : ℕ) :=
  (((H i)⁻¹:ℝ):ℂ) * InfiniteBox.physical l (A i) (Free.cube c)

theorem modulus (q : ∀ n, hits l n c (A n) (H n)) :
    Tendsto (fun i => ‖scaled l c A H i‖) atTop (𝓝 1) := by
  have v : Tendsto slack atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t := (tendsto_const_nhds (x:=(1:ℝ))).sub v
  rw [sub_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds
    (fun i => (q i).norm.1.le) (fun i => (q i).norm.2.le)

theorem phase (q : ∀ n, hits l n c (A n) (H n)) :
    ∃ (z : ℂ) (φ : ℕ → ℕ), ‖z‖ = 1 ∧ StrictMono φ ∧
      Tendsto (scaled l c A H ∘ φ) atTop (𝓝 z) := by
  have a : ∀ i, scaled l c A H i ∈ Metric.closedBall (0:ℂ) 1 :=
    fun i => by rw [Metric.mem_closedBall,dist_zero_right]; exact (q i).norm.2.le
  obtain ⟨z,_,φ,t,h⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq a
  exact ⟨z,φ,tendsto_nhds_unique h.norm ((modulus q).comp t.tendsto_atTop),t,h⟩

theorem small (q : ∀ n, hits l n c (A n) (H n)) :
    Tendsto (fun i => (H i)⁻¹) atTop (𝓝 0) := by
  have t : Tendsto H atTop atTop := tendsto_atTop_mono
    (fun n => (q n).1.le) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp t

#print axioms modulus
#print axioms phase
#print axioms small

end LocalPair
end FiveBox
end YMCS.Marked.FiniteLevel
