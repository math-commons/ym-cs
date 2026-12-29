import FiveMesh

/-! A sufficient bound on unrounded shapes can be checked with independent
roundings. Track the full factor two in each test. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ObservationGrid Torus.ShortTrace

variable {g R S t x y : ℝ} {k : ℤ} {P : Period → ℝ} {D : ℕ}
    {F : Box} {ε A γ : ℝ}

def Fits (F : Box) (ε A γ : ℝ) : Prop :=
  |F 1 1 1 - (A + γ)| ≤ ε ∧ |F 1 1 3 - (3*A + γ)| ≤ ε ∧
  |F 1 3 3 - (9*A + γ)| ≤ ε ∧ |F 3 3 3 - (27*A + γ)| ≤ ε ∧
  |F 2 2 2 - (8*A + γ)| ≤ ε

theorem Fits.losses (w : Fits F ε A γ) :
    |delta F| ≤ 2*ε ∧ |logB F - γ| ≤ 2*ε := by
  obtain ⟨a,b,c,d,e⟩ := w
  simp only [abs_le] at a b c d e
  simp only [delta, logB, abs_le]
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma Fits.upper (w : Fits F ε A γ) :
    delta F ≤ 2*ε ∧ exp (logB F) ≤ exp γ * exp (2*ε) := by
  obtain ⟨a,b⟩ := w.losses
  rw [← exp_add,exp_le_exp]
  exact ⟨(abs_le.mp a).2,by linarith [(abs_le.mp b).2]⟩

variable {ι : Type*} {u : Filter ι} [u.NeBot] {m : Family ι S}

theorem mesh_sufficient (hg : 0 < g) (w : Candidate g k P) (hS : 0 < S)
    (hR : 0 < R) (s : FiveMeshes R u m)
    (h : ∀ᶠ i in u, ∃ A γ : ℝ, Fits (measured g k m i) ε A γ ∧
      exp γ ≤ (D:ℝ)+1/8)
    (e : 256*ε*((D:ℝ)+1) ≤ 1) :
    Small (box P R) D ∧ delta (box P R) ≤ 2*ε := by
  have l := mesh_tests hg w hS hR s
  have a : delta (box P R) ≤ 2*ε := by
    apply le_of_tendsto l.1
    filter_upwards [h] with i p
    obtain ⟨_,_,q,_⟩ := p
    exact q.upper.1
  refine ⟨⟨?_,?_⟩,a⟩
  · have q := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (D:ℝ)+1)
    linarith only [q,e]
  apply le_of_tendsto l.2
  filter_upwards [h] with i p
  obtain ⟨_,_,q,b⟩ := p
  have r : 0 ≤ ε := (abs_nonneg _).trans q.1
  have s : 256*ε ≤ 1 := by nlinarith only [e,mul_nonneg r (Nat.cast_nonneg (α := ℝ) D)]
  refine q.upper.2.trans ((mul_le_mul b
    (exp_estimate (x := 2*ε) (by linarith) (by linarith)) (exp_pos _).le
    (by positivity)).trans ?_)
  nlinarith only [e,r]

theorem from_measured (hg : 0 < g) (w : Candidate g k P) (hS : 0 < S)
    (hR : 0 < R) (s : FiveMeshes R u m)
    (h : ∀ᶠ i in u, ∃ A γ : ℝ, Fits (measured g k m i) ε A γ ∧
      exp γ ≤ (D:ℝ)+1/8)
    (e : 256*ε*((D:ℝ)+1) ≤ 1) (z : ℝ) :
    let G := box (slide P z) R
    ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ ∀ t ∈ band, ∀ x ∈ band, ∀ y ∈ band,
      |G t x y - (log d + (G 1 1 1 - log d)*t*x*y)| ≤ 6880*ε := by
  obtain ⟨a,b⟩ := mesh_sufficient hg w hS hR s h e
  obtain ⟨d,p,q,r⟩ := actual_fit hg w hR z a
  refine ⟨d,p,q,fun t i x j y l => (r t i x j y l).trans ?_⟩
  rw [(pressure_cancel P R z).1]
  linarith only [b]

end YMCS.Five
end
