import FiveCopies

/-! One cofinal collection of mesh witnesses suffices for the scalar fit.
The pressure and offset are allowed to vary with the mesh. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ObservationGrid Torus.ShortTrace

variable {g R S ε : ℝ} {k : ℤ} {P : Period → ℝ} {D : ℕ}

def Witness (g : ℝ) (k : ℤ) (S R ε : ℝ) (D : ℕ) : Prop :=
  ∃ᶠ r in base S R, ∃ A γ : ℝ, Fits (raw g k r) ε A γ ∧ exp γ ≤ (D:ℝ)+1/8

theorem Witness.small (h : Witness g k S R ε D) (hg : 0 < g) (w : Candidate g k P)
    (hS : 0 < S) (hR : 0 < R) (e : 256*ε*((D:ℝ)+1) ≤ 1) :
    Small (box P R) D ∧ delta (box P R) ≤ 2*ε := by
  obtain ⟨_,a,b⟩ := raw_limits hg w hS hR
  have d : delta (box P R) ≤ 2*ε := le_of_tendsto_of_frequently a (h.mono fun r v => by
    obtain ⟨_,_,t,_⟩ := v
    exact t.upper.1)
  refine ⟨⟨?_,?_⟩,d⟩
  · have q := mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ (D:ℝ)+1)
    linarith only [q,e]
  apply le_of_tendsto_of_frequently b
  apply h.mono
  intro r v
  obtain ⟨_,_,t,s⟩ := v
  have j : 0 ≤ ε := (abs_nonneg _).trans t.1
  have u : 256*ε ≤ 1 := by nlinarith only [e,mul_nonneg j (Nat.cast_nonneg (α := ℝ) D)]
  refine t.upper.2.trans ((mul_le_mul s
    (exp_estimate (x := 2*ε) (by linarith) (by linarith)) (exp_pos _).le
    (by positivity)).trans ?_)
  nlinarith only [e,j]

theorem Witness.fit (h : Witness g k S R ε D) (hg : 0 < g) (w : Candidate g k P)
    (hS : 0 < S) (hR : 0 < R) (e : 256*ε*((D:ℝ)+1) ≤ 1) (z : ℝ) :
    let G := box (slide P z) R
    ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ ∀ t ∈ band, ∀ x ∈ band, ∀ y ∈ band,
      |G t x y - (log d + (G 1 1 1 - log d)*t*x*y)| ≤ 6880*ε := by
  obtain ⟨a,b⟩ := h.small hg w hS hR e
  obtain ⟨d,p,q,r⟩ := actual_fit hg w hR z a
  refine ⟨d,p,q,fun t i x j y l => (r t i x j y l).trans ?_⟩
  rw [(pressure_cancel P R z).1]
  linarith only [b]

theorem Witness.of_sequence (r : ℕ → Mesh S)
    (v : Tendsto (fun j => (r j).a) atTop (𝓝 0))
    (w : Tendsto (fun j => lengths (r j)) atTop (𝓝 (cell R R R)))
    (b : ∃ᶠ j in atTop, ∃ A γ : ℝ, Fits (raw g k (r j)) ε A γ ∧ exp γ ≤ (D:ℝ)+1/8) :
    Witness g k S R ε D := by
  have t : Tendsto r atTop (base S R) := tendsto_comap_iff.mpr (v.prodMk_nhds w)
  exact fun h => b (t.eventually h)

theorem five_box_reduction (k : ℤ) (hg : 0 < g) (hS : 0 < S) (hR : 0 < R) :
    ∃ P, Candidate g k P ∧ TrueLimit g k P ∧
    (base S R).NeBot ∧
    (∀ x ∈ band, ∀ y ∈ band, 0 ≤ bend (box P R) x y ∧
      bend (box P R) x y ≤ 8*delta (box P R)) ∧
    ∀ D : ℕ, ∀ ε : ℝ, 256*ε*((D:ℝ)+1) ≤ 1 → Witness g k S R ε D →
    ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ ∀ t ∈ band, ∀ x ∈ band, ∀ y ∈ band,
      |box P R t x y - (log d + (box P R 1 1 1 - log d)*t*x*y)| ≤ 6880*ε := by
  obtain ⟨P,w,u,_⟩ := Descent.common_profile k hg
  have eq : slide P 0 = P := by funext L; simp [slide]
  have q := actual_trace hg w hR 0
  rw [eq] at q
  refine ⟨P,w,u,base_live hS hR,fun _ a _ b => q.curved.line_bound a b,?_⟩
  intro D ε e h
  have v := h.fit hg w hS hR e 0
  rwa [eq] at v

end YMCS.Five
end
