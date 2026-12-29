import ThinSigned

/-!
# An exact two-partition-function test at every rank ceiling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Thin
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

def Two (g : ℝ) (k : ℤ) (S t C : ℝ) :=
  ∃ R : ℝ, 0 < R ∧ ∃ᶠ o in meshes S R t, raw g k o ≤ C

lemma late (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S)
    (h : Stable (Stress.rect P) r) (j : (r:ℝ) < C) (p : 0 < t) (b : t ≤ 1/2) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ o in meshes S R t, raw g₂ k o < C := by
  obtain ⟨_,d,o,v,w⟩ := h
  filter_upwards [(reading_limit w o p b).eventually
    (gt_mem_nhds (lt_of_le_of_lt (Nat.cast_le.mpr v) j)),eventually_gt_atTop 0] with R u e
  exact (raw_limit a q i e p).eventually (gt_mem_nhds u)

theorem two_iff (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S)
    (h : Enough r B) (p : 0 < t) (b : t ≤ 1/2)
    (j : (r:ℝ) < C) (v : C ≤ ((r:ℝ)+1)*(1-(B*t)^2)) :
    Two g₂ k S t C ↔ Stable (Stress.rect P) r := by
  constructor
  · rintro ⟨R,u,w⟩
    exact h.2 a q u p b ((le_of_tendsto_of_frequently (raw_limit a q i u p) w).trans v)
  intro w
  obtain ⟨R,u,c⟩ := ((eventually_gt_atTop 0).and (late a q i w j p b)).exists
  haveI := live i u p
  exact ⟨_,u,(c.mono fun _ y => le_of_lt y).frequently⟩

lemma short : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc (0:ℝ) (1/2) :=
  Ioc_mem_nhdsGT (by norm_num)

lemma cap_limit (r : ℕ) (B : ℝ) :
    Tendsto (fun t => ((r:ℝ)+1)*(1-(B*t)^2)) (𝓝[>] 0) (𝓝 ((r:ℝ)+1)) := by
  have v : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using ((((v.const_mul B).pow 2).const_sub 1).const_mul ((r:ℝ)+1))

theorem exact_test (o : 0 < r) (j : (r:ℝ) < C) (v : C < (r:ℝ)+1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {g : ℝ} {m : ℤ} {Q : Period → ℝ} {S : ℝ},
      Candidate g m Q → 0 < g → 0 < S → (Two g m S t C ↔ Stable (Stress.rect Q) r) := by
  obtain ⟨B,h⟩ := (enough o).exists
  filter_upwards [short,(cap_limit r B).eventually (lt_mem_nhds v)] with t p d
  exact fun a q i => two_iff a q i h p.1 p.2 j d.le

#print axioms late
#print axioms two_iff
#print axioms short
#print axioms cap_limit
#print axioms exact_test

end YMCS.Five.Exterior.OneSquare.Thin
