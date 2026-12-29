import SequenceInterval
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

def BoxControl (k : ℤ) :=
  ∀ {R g : ℝ}, 0 < R → 0 < g → ∀ K : Set Period, IsCompact K → K ⊆ sizes →
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ ∀ r : Mesh R, r.a < δ → lengths r ∈ K →
      c ≤ (partition g k r).re ∧ (partition g k r).re ≤ C

theorem CompactPrices.boxes (p : CompactPrices k) : BoxControl k := by
  intro R g hR hg K c d
  suffices ∃ δ C : ℝ, 0 < δ ∧ ∀ r : Mesh R, r.a < δ → lengths r ∈ K →
      logTrace g k r ≤ C by
    obtain ⟨δ,C,q,z⟩ := this
    exact ⟨δ,_,_,q,exp_pos (-C),fun r h e => inside_interval hg k r (z r h e)⟩
  by_contra! h
  choose r u m b using fun i : ℕ => h (1/((i:ℝ)+1)) i (by positivity)
  obtain ⟨L,hL,φ,t,v⟩ := c.tendsto_subseq (x := lengths ∘ r) m
  have e : Tendsto (fun i => (r i).a) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => (r _).pos.le) (fun i => (u i).le)
  obtain ⟨C,w⟩ := p.bounded hR hg (d hL)
  have y : Tendsto (r ∘ φ) atTop (approach thermalNode L) :=
    tendsto_comap_iff.mpr ((e.comp t.tendsto_atTop).prodMk_nhds v)
  obtain ⟨i,x,j⟩ := ((y.eventually w).and
    ((tendsto_natCast_atTop_atTop.comp t.tendsto_atTop).eventually (eventually_gt_atTop C))).exists
  exact (not_lt.mpr x) (j.trans (b _))

end
end YMCS.Torus.ObservationGrid
