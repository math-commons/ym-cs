import WilsonMomentSpectral
import WilsonCubicPeriod
import WilsonContactLimit
/-!
# Wilson two-point functions and positive thermal laws at a fixed quantized level
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}


open Time.Beam Quadrature

structure Limit (l : ℕ+) (M : Shape) (h : ℕ) (β : ℝ) (k : ℕ) (s θ : ℝ)
    (φ : ℕ → ℕ) (G : ℝ → ℝ) (μ : FiniteMeasure Band) : Prop where
  pair : pairLimit l M h β k s θ φ G
  limit (q : ℝ) : q ∈ Set.Ioo (0:ℝ) 1 →
    ∀ u : ℕ → ℤ, Near (span (lattice l M) ∘ φ) atTop u q →
    Tendsto (fun i => normalized (levelβ l β (φ i)) k (squareAt l M h s (φ i)) (u i))
      atTop (𝓝 (G q : ℂ))
  integrable : IntegrableOn G (Set.Ioo 0 1)
  contact : Tendsto
      (fun i => ∫ q in Set.Ioo (0:ℝ) 1, ‖sampled l M h β k s (φ i) q - (G q:ℂ)‖)
        atTop (𝓝 0)
  thermal : Spectral G μ

def Simultaneous (l : ℕ+) (M : Shape) (h : ℕ) (β : ℝ) (k : ℕ) (t θ : ℝ) : Prop :=
  ∀ w : ℕ → ℝ, (∀ i, w i ∈ Set.Ioc 0 t) →
    ∃ (φ : ℕ → ℕ) (G : ℕ → ℝ → ℝ) (μ : ℕ → FiniteMeasure Band), StrictMono φ ∧
      ∀ i, Limit l M h β k (w i) θ φ (G i) (μ i)

theorem Setup.simultaneous (u : Setup l M h β k t θ) : Simultaneous l M h β k t θ := by
  intro w c
  obtain ⟨φ,G,d,j⟩ := u.joint w c
  choose μ p using fun i => spectral (j i).1
  refine ⟨φ,G,μ,d,?_⟩
  intro i
  have r := (j i).L1 u d (c i)
  exact ⟨j i,fun _ v => (j i).actual u (c i) d v,r.1,r.2,p i⟩

theorem square_spectrum (k : ℕ) :
    ∃ l : ℕ+, Odd l.val ∧ 32 ≤ l.val ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ (h : ℕ+) (r : ℝ), 0 < r ∧
      ∀ z : ℝ, 0 < z → z ≤ r → Simultaneous l (cube h) h.val (10*h.val/z) k t θ := by
  obtain ⟨l,o,e,t,b,c,p⟩ := fixed_level k
  refine ⟨l,o,e,t,b,c,?_⟩
  intro θ v y
  obtain ⟨h,r,w,d⟩ := p θ v y
  exact ⟨h,r,w,fun z j a => (d z j a).simultaneous⟩

#print axioms Limit
#print axioms Simultaneous
#print axioms Setup.simultaneous
#print axioms square_spectrum
end YMCS.Torus.WilsonLoop.Profile
