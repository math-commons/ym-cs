import SequenceExtract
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

def SamplesAt (R : ℝ) (a : ℕ → ℝ) := {r : ℕ × Mesh R // r.2.a = a r.1}
def display (x : SamplesAt R a) := thermalNode x.val.2
def labels (x : SamplesAt R a) := x.val.1
def realizes (x : SamplesAt R a) := x.val.2

def along (R : ℝ) (a : ℕ → ℝ) (L : Period) :=
  approach (display (R := R) (a := a)) L

lemma hits (hR : 0 < R) (v : Tendsto a atTop (𝓝[>] 0)) (h : L ∈ sizes) :
    (along R a L).NeBot := by
  apply Filter.comap_neBot
  intro t ht
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨i,r,x,j,q,_⟩ := (v.eventually (sampling_at hR h he)).exists
  refine ⟨⟨(i,r),x⟩,sub ?_⟩
  change dist (r.a,lengths r) ((0:ℝ),L) < ε
  rw [Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_lt ((abs_of_pos r.pos).trans_lt j) q

lemma shown (R : ℝ) (a : ℕ → ℝ) (L : Period) :
    Tendsto display (along R a L) (𝓝 (0,L)) := tendsto_comap

end
end YMCS.Torus.ObservationGrid
