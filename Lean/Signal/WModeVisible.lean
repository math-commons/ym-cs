import WModeTrial
/-! Fixed, nonstationary physical momentum from the finite Schur and comparison estimates. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

open Time.Separation
variable {β δ A B : ℝ} {a : ℕ} {f : Bump}

def Certified (M : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ) (p : ℕ)
    (f : Bump) (δ A B : ℝ) (i : ℕ) :=
  ∃ Q, Trial (M i) (b i) k (L i p) f δ A B Q

variable {M : ℕ → Shape} {b : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {θ : ℝ} {R : Responses} {p : ℕ}

lemma trial_jump (m : RefinesSpace M) (u : TorusLimit M b k L θ R)
    (d : 0 < δ) (y : 0 ≤ B) (s : 128*B < A) (g : 0 < f.mass)
    (c : ∃ᶠ i in atTop, Certified M b k L p f δ A B i) :
    ∃ᶠ i in atTop, Evidence M b k L p (localTest f) (δ^2) δ (A^2 * f.mass^2 / 8) i := by
  have a := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (u.tests p).prices.grows).eventually
    (eventually_ge_atTop (1/δ^2))
  have h := (f.mass_limit m).eventually (lt_mem_nhds (half_lt_self g))
  apply (c.and_eventually (a.and (h.and (u.tests p).legal))).mono
  rintro i ⟨⟨Q,t⟩,v,w,e⟩
  have r : 1 ≤ δ^2 * (M i 2).val := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < δ^2)).mp v
  obtain ⟨x,l,z⟩ := t.witness e.1 d r y s ((half_pos g).trans w)
  refine ⟨x,l,le_trans ?_ z⟩
  have j : (f.mass/2)^2 ≤ (f.total (M i))^2 := by gcongr
  linarith only [mul_le_mul_of_nonneg_left j (sq_nonneg A)]

theorem visible (θ : ℝ) (d : 0 < δ) (l : δ < 1/2)
    (y : 0 ≤ B) (s : 128*B < A) (g : 0 < f.mass) :
    ∃ (S : Finset Index) (η : ℝ), 0 < η ∧ (∀ m ∈ S, Odd (m 0)) ∧
      ∀ {M : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {L : ℕ → ℕ → ℕ} {R : Responses} {p : ℕ},
      RefinesSpace M → TorusLimit M b k L θ R →
      (∃ᶠ i in atTop, Certified M b k L p f δ A B i) →
      ∃ m ∈ S, ActiveMode R p m (δ^2) δ η := by
  have a : 0 < A := by linarith
  obtain ⟨S,η,r,h,w⟩ := odd_response (localTest f) (contrast_bound f) θ
    (sq_pos_of_pos d) (by nlinarith) l (show 0 < A^2 * f.mass^2 / 8 by positivity)
  exact ⟨S,η,r,h,fun m u c => w u (trial_jump m u d y s g c)⟩

#print axioms visible

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
