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

def truePrice (a : ℕ → ℝ) (g : ℝ) (k : ℤ) :=
  fun i => bulkPrice (bare k (beta g (a i)))
def meanDiff (a w : ℕ → ℝ) (g : ℝ) (k : ℤ) :=
  fun i => (w i - truePrice a g k i)/(a i)^3

lemma switch_price (p : ∀ i, 0 < a i) (w : ℕ → ℝ) (g : ℝ) (k : ℤ) (i : ℕ × Shape) :
    delivered a (truePrice a g k) g k i = delivered a w g k i +
      massVol (sides (a i.1) i.2)*meanDiff a w g k i.1 := by
  simp only [delivered,ShortTrace.normalized,meanDiff,mass_eq]
  have := p i.1
  field_simp
  ring

def Growth (f : Period → ℝ) :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ L : Period, (∀ i, R ≤ L i) →
    0 ≤ f L ∧ f L ≤ C*walls L

lemma Profile.growth (p : ∀ i, 0 < a i) (v : Profile a (truePrice a g k) g k f)
    (q : 0 < g) (b : SurfaceBound k) : Growth f := by
  intro R t
  obtain ⟨C,δ,y,u,h⟩ := b g (R/2) q (half_pos t)
  refine ⟨C,y,?_⟩
  intro L s
  have hv : L ∈ sizes := fun i => t.trans_le (s i)
  obtain ⟨z,w⟩ := v.2 L hv
  letI := z
  have d := global_size a L
  have e : ∀ᶠ i : ℕ × Shape in boxes a L, trim (R/2) (a i.1) i.2 :=
    eventually_all.mpr fun j => ((tendsto_pi_nhds.mp d.snd_nhds j).eventually
      (lt_mem_nhds ((half_lt_self t).trans_le (s j)))).mono fun i h => h.le
  have r : ∀ᶠ i in boxes a L,
      0 ≤ delivered a (truePrice a g k) g k i ∧ delivered a (truePrice a g k) g k i ≤
        C*walls (sides (a i.1) i.2) := by
    filter_upwards [d.fst_nhds.eventually (gt_mem_nhds u),e] with i x k
    rw [walls_eq]
    exact h (p i.1) x _ k
  exact ⟨ge_of_tendsto w (r.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto w ((wall_limit a L).const_mul _) (r.mono fun _ h => h.2)⟩

end
end YMCS.Torus.ObservationGrid
