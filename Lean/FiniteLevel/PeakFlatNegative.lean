import PeakFlatSignal
/-!
# Lattice instability at an actual maximizer from raw local estimates
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]

theorem raw_instability (hs : 0 < s) (hk : 0 ≤ K) (hg : 0 ≤ G)
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hq : 0 ≤ q) (hl : 0 ≤ l) :
    ∃ (R : ℝ) (N : ℕ) (t₀ h₀ : ℝ), 0 < R ∧ 0 < N ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 < h₀ ∧
    ∀ t, 0 < t → t ≤ t₀ → ∀ h, 0 < h → h ≤ t^3 → h ≤ h₀ →
    ∀ (M : Shape) (U : Field M) (o : Site M) (i : Axis),
      Wide M h (max s R) → Cap U h → LinkCap U h G → Attains U h o i →
      Regularity (dual U h i) o h s K →
      Quad (radius h o) h R (4*geo R N) c (dual U h) →
      ∃ n, Width U h t n ∧ ∀ W : Axis → Uniform M,
        Spread (direct U) (dual U h) W q → (∀ j, ‖W j‖ ≤ l) →
        Force U h W (radius h o) (2*geo R N+16*t) t →
        Negative U h t m (probe o h R N (trial U h n)) := by
  obtain ⟨r,t₁,rp,_,tp,keep⟩ := persistent hs hk hg
  obtain ⟨R,N,t₂,high,hn,p,d,main⟩ := instability rp hc hm hq hl
  refine ⟨R,N,min t₁ t₂,min (1/2) (r/6),rp.trans_le high,hn,by positivity,
    (min_le_right _ _).trans d,by positivity,?_⟩
  intro t ht a h hh low b M U o i wide u f peak e g
  have small := b.trans (min_le_left _ _)
  have r₀ := b.trans (min_le_right _ _)
  obtain ⟨n,z,y⟩ := main t ht (a.trans (min_le_right _ _)) h hh low (by linarith)
    M U o (fun j => (le_max_right _ _).trans (wide j)) u g
  have v := keep h t hh small (by linarith) ht (a.trans (min_le_left _ _)) M U o i n
    u f (fun j => (le_max_left _ _).trans (wide j)) peak e z
  exact ⟨n,z,fun W row size force => y W row size force ⟨i,v⟩⟩

#print axioms raw_instability

end YMCS.Peak.Lattice
