import SignedFiveSiteTail
/-! Arbitrary subsets of all sites. All overlaps and all orientations may be tested together. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

theorem site_ready (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c)
    (e : 0 < w) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ (u : Site q.sides → Probe) (t : ℝ),
      c*MarkFlow.radius (beta 1 q.a/l) ≤ t → (∀ x, Signal w t (u x)) →
        ∃ d : ℕ, 0 < d ∧ Truncated (manyAt q k u) d 1 (q.a^j) := by
  obtain ⟨δ,a,b⟩ := enough_slots h e
  filter_upwards [b,funded_eventually k h,funded_eventually 0 h,
    echoes k h p y e (j+1+1),echoes 0 h p y e (2*(j+1)+1+1),debt_paid k h a]
    with q v z x m r t u t₀ g s
  exact ⟨_,blocks_pos δ q,site_truncated (at_depth v z m e) (at_depth v x r e)
    t (blocks_pos _ q) u g s⟩

theorem full_site (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c)
    (e : 0 < w) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ (u : Site q.sides → Probe) (t : ℝ),
      c*MarkFlow.radius (beta 1 q.a/l) ≤ t → (∀ x, Signal w t (u x)) →
        ∀ S : Finset (Site q.sides), ‖1 - manyAt q k u ∅ S‖ ≤ q.a^(j+1) := by
  filter_upwards [site_ready k h p y e (4+(j+1)),site_rate L,
    (spacing L).eventually (gt_mem_nhds zero_lt_one)] with q v b a u t z g S
  obtain ⟨d,r,x⟩ := v u t z g
  have m : (S.card:ℝ) ≤ Forest.count q.sides := by
    unfold Forest.count
    exact_mod_cast card_le_univ S
  obtain ⟨s,t₀⟩ := small_cost j a.le b m
  rw [← reading_start q k u]
  exact (x.remove r S s).trans t₀

end YMCS.Marked.Shell.LocalPhase
end
