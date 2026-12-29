import DepthSigned
import DepthTests

/-! Choose the measurement with a trace on the same setup. -/
set_option autoImplicit false
open Real Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements Bridge.Chart ShortTrace
open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
open YMCS.Depth
variable {l m : ℕ+} {k : ℤ} {τ R t x y V b σ : ℝ}

open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
open Vacuum.Comparison Vacuum.Slice.Continuation Vacuum.Forest.Repeated
variable {r : Recipe l τ k} {P : ℝ → Shape} {H₀ : ℕ} {E : ℝ}

theorem traced_patterns (ht : Tracing r.setup r.γ r.D E H₀)
    (g : Measurement r P R V b) (u : SignedTest r.setup r.γ r.D E H₀)
    (a : ShortTriple R t x y) :
    ∀ᶠ B : ℝ in atTop, ∀ δ : ℝ, 0 < δ → ∃ d : ℕ,
      ∀ F, B ≤ F → F < B*l.val → ∀ n n' : ℕ, d ≤ n → d ≤ n' →
        Patterns r (atStop t x y F) (P B) F n n' δ := by
  obtain ⟨B₀,c⟩ := ht.cap u
  filter_upwards [g.universal,eventually_ge_atTop B₀,eventually_ge_atTop R⁻¹] with B q f z
  intro δ h
  obtain ⟨d,w⟩ := c (B*l.val) (P B) δ h
  refine ⟨d,?_⟩
  intro F j k n n' i i'
  obtain ⟨J,J',v,v',e⟩ := w F (f.trans j) k.le n n' i i'
  obtain ⟨s,_,_⟩ := (q _ j k n).2 J v _ (a.room g.radius g.room (z.trans j)).2
  exact ⟨s,J,J',0,v,v',fun x => by simpa only [sub_zero,topLog] using e (pulledBox s x)⟩

theorem traced_first (ht : Tracing r.setup r.γ r.D E H₀)
    (g : Measurement r P R V b) (u : SignedTest r.setup r.γ r.D E H₀)
    (a : ShortTriple R t x y) (m : ℕ+) : PatternFirst r m P t x y := by
  intro C
  obtain ⟨B,f,h⟩ := ((eventually_ge_atTop C).and (traced_patterns ht g u a)).exists
  refine ⟨B,f,?_⟩
  intro δ e
  obtain ⟨d,w⟩ := h δ e
  exact ⟨d,fun F j k n i z _ _ => w F j k n (n+z) i (by omega)⟩

theorem traced_second (ht : Tracing r.setup r.γ r.D E H₀)
    (g : Measurement r P R V b) (u : SignedTest r.setup r.γ r.D E H₀)
    (a : ShortTriple R t x y) (hl : 1 < l.val) : PatternSecond r P t x y := by
  intro K A
  have y : 1 < (l.val:ℝ) := by exact_mod_cast hl
  obtain ⟨i,f,h⟩ := ((eventually_ge_atTop A).and
    ((tendsto_pow_atTop_atTop_of_one_lt y).eventually (traced_patterns ht g u a))).exists
  refine ⟨i,f,?_⟩
  intro δ e
  obtain ⟨d,w⟩ := h δ e
  exact ⟨d,fun n j _ => w _ le_rfl (lt_mul_of_one_lt_right (by positivity) y) n (n+1) j
    (by omega)⟩

theorem traced_selection (h : TrialTestedCoupled l τ k) (hl : 32 ≤ l.val) (ht : 0 < τ)
    (s₀ : CanonicalPrices k) (lim : ∀ n, FormLimit l τ n ∧ PathLimit l τ n) :
    ∃ (r : Recipe l τ k) (V b E : ℝ) (H₀ : ℕ), 0 < V ∧ 0 < b ∧
      Tracing r.setup r.γ r.D E H₀ ∧
      ∀ R, 0 < R → 54*R^3 ≤ r.V → 54*R^3 ≤ V*fraction R →
        ∃ P, Measurement r P R V b := by
  obtain ⟨q,γ,A,C,μ,E,H₀,gate,w,ready⟩ := setup_trial h
  obtain ⟨p,m,f,b,u,r₀⟩ := choose_trial_inner w gate ready
  have r := trial_equips r₀
  obtain ⟨_,_,_,_,_,s⟩ := r.ready_along hl ht b
  obtain ⟨b₀,V,hb,x,y⟩ := priced_grid hl ht b s f
  obtain ⟨U,d,c⟩ := control hl ht b s f
  obtain ⟨H,z⟩ := c.charges
  let t : Recipe l τ k := ⟨p,γ,A,_,U,d,H,physical hl ht b s,z⟩
  refine ⟨t,V,b₀,E,H₀,x,hb,⟨u,⟨C,μ,b⟩,r₀,lim⟩,?_⟩
  intro R v i j
  obtain ⟨P,z₀,z₁⟩ := universal_choice (r := t) (y _ v).1
  obtain ⟨σ,g,u⟩ := center_window (by omega) ht b v
  exact ⟨P,v,x,hb,i,j,z₀,z₀.samples (y _ v).2 hb v j g u,z₁,(y _ v).2,fun _ _ _ a => z₁.tracks hb v j a s₀ g u,
    z₁.iff (by omega) hb v i j s₀ g u⟩

end
end YMCS.Torus.ObservationGrid
