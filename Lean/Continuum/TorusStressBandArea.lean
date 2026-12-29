import TorusStressBandPrice
/-! A compact spatial region has a uniform gap above a band of size d precisely when every ground count is at most d. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}
variable {S : Spectrum (rect P)} {z₀ : ℝ × ℝ} {V : Region}

def BandOver (S : Spectrum (rect P)) (V : Region) (d : ℕ) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ ∀ w ∈ V, After (atShape S w) d μ

theorem band_iff (h : Regular P) (S : Spectrum (rect P)) (c : IsCompact V)
    (p : V ⊆ spatial) :
    BandOver S V d ↔ ∀ w ∈ V, groundCount S w ≤ d := by
  constructor
  · rintro ⟨μ,a,b⟩ w e
    exact (b w e).ceiling (S.heat _ _ (p e).1 (p e).2) a
  intro b
  refine compact_lower (G:=fun w μ => After (atShape S w) d μ) c
    (fun _ _ _ _ a u j v i => a.trans (u j v i)) ?_
  intro w e
  have m := family_within h S (p e) V
  obtain ⟨t,r,l⟩ := m.ceiling
  refine ⟨bandScale d t,bandScale_pos d r,?_⟩
  filter_upwards [l,m.lists] with z g i
  have a : (multiplicity (atShape S w):ℝ) ≤ (d:ℝ) :=
    by exact_mod_cast (show multiplicity (atShape S w) ≤ d from b w e)
  exact band_price i r (by linarith)

lemma bounded_count (h : Regular P) (S : Spectrum (rect P)) (c : IsCompact V)
    (p : V ⊆ spatial) :
    ∃ d : ℕ, ∀ w ∈ V, groundCount S w ≤ d := by
  have u : ContinuousOn (fun w => effective (along P w) 1) V :=
    fun w e => ((family_at h S (p e)).approx one_pos).mono_left nhdsWithin_le_nhds
  obtain ⟨B,b⟩ := c.bddAbove_image u
  obtain ⟨n,a⟩ := exists_nat_gt B
  refine ⟨n,fun w e => ?_⟩
  have q := (family_at h S (p e)).base
  have z := ((counted q).mass_lower q one_pos).trans (effective_ge q one_pos)
  have v := z.trans ((b (Set.mem_image_of_mem _ e)).trans a.le)
  exact_mod_cast v

theorem compact_band (h : Regular P) (S : Spectrum (rect P)) (c : IsCompact V)
    (p : V ⊆ spatial) : ∃ d : ℕ, BandOver S V d := by
  obtain ⟨d,u⟩ := bounded_count h S c p
  exact ⟨d,(band_iff h S c p).mpr u⟩

end YMCS.Marked.Stress
end
