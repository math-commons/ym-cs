import SequenceCompact
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Vacuum.Slice.Continuation.Combined.Axial
open RegularCover
variable {τ γ D D' V d : ℝ} {H : ℝ → ℝ} {p : Setup l τ k}

variable {a : ℕ → ℝ} {φ : ℕ → ℕ} {B : ℝ} {u : ℕ → ℝ} {n : ℕ → ℕ}

variable {f : Period → ℝ}

set_option maxHeartbeats 640000 in
lemma SelectedLimit.read (h : SelectedLimit a g k f) (hR : 0 < R)
    (v : L ∈ sizes) {r : ℕ → Mesh R} (e : ∀ i, (r i).a = a i)
    (t : Tendsto (thermalNode ∘ r) atTop (𝓝 (0,L))) :
    Tendsto (partition g k ∘ r) atTop (𝓝 (change f R L : ℂ)) := by
  let x : ℕ → SamplesAt R a := fun i => ⟨(i,r i),e i⟩
  have c : Tendsto x atTop (along R a L) := tendsto_comap_iff.mpr t
  have w := ((h R hR).1.2 L v).2.comp c
  simpa only [Function.comp_def,x,realizes] using w

lemma CompactPrices.cluster (p : CompactPrices k) (hR : 0 < R) (hg : 0 < g)
    (h : L ∈ sizes) {r : ℕ → Mesh R} (t : Tendsto (thermalNode ∘ r) atTop (𝓝 (0,L))) :
    ∃ (φ : ℕ → ℕ) (z : ℝ), StrictMono φ ∧ 0 < z ∧
      Tendsto (partition g k ∘ r ∘ φ) atTop (𝓝 (z:ℂ)) := by
  have v : Tendsto (fun i => (r i).a) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨t.fst_nhds,Eventually.of_forall fun i => (r i).pos⟩
  obtain ⟨φ,_,f,q,_,s⟩ := p g hg _ (fun i => (r i).pos) v
  exact ⟨φ,_,q,(s R hR).2.1 L h,
    s.read hR h (r := r ∘ φ) (fun _ => rfl) (t.comp q.tendsto_atTop)⟩

end
end YMCS.Torus.ObservationGrid
