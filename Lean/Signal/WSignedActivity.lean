import WSignedUniform
/-! Strict temporal variation of the normalized thin square on the entire refinement schedule. -/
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
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

def ActiveSquare (l : ℕ+) (k : ℕ) (h : ℕ+) (θ α z : ℝ) :=
  UniformSignal l k h α z ∧
  (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    Witness l k h θ α z (φ ∘ ψ)) ∧
  (∀ (φ : ℕ → ℕ) (G : ℝ → ℝ), StrictMono φ →
    Profile.Represents (span (Mesh l h) ∘ φ) (aligned l k h α z ∘ φ) atTop G → Dynamic G)

theorem Regime.active (r : Regime l k h t θ α z)
    (a : 10*α ∈ Set.Ioc (0:ℝ) t) : ActiveSquare l k h θ α z := by
  refine ⟨r.uniform a,fun _ m => r.extract a m,?_⟩
  intro φ G m v
  have test : OpenData (Mesh l h) (ScaleAt l h z) k
      (fun i => boxSquare (Mesh l h i) (side l h.val (10*α) i)) θ atTop := r.1.fixed a
  have d := test.pull m.tendsto_atTop
  have u := d.interior v
  have e : (1/4:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have j : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨η,g,y⟩ := (r.uniform a).2 _ j _ e (by norm_num) _ _
    (test.prices.samples _) (test.prices.samples _)
  have near (t : ℝ) : Near (span (Mesh l h) ∘ φ) atTop
      (slotAt (span (Mesh l h)) t ∘ φ) t :=
    Tendsto.comp (test.prices.samples _) m.tendsto_atTop
  have b := (v _ e _ (near _)).sub (v _ j _ (near _))
  exact dynamical u e (sub_pos.mp (g.trans_le (ge_of_tendsto b (m.tendsto_atTop.eventually y))))

theorem active_squares :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → ∀ k : ℕ,
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ H : ℕ, ∀ h : ℕ+, H ≤ h.val →
      ∀ θ : ℝ, 0 < θ → θ < 1 →
        ∀ᶠ α : ℝ in 𝓝[>] 0, 10*α ∈ Set.Ioc (0:ℝ) t ∧
          ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧ Windows l k h t θ z ∧
            Detected l k h θ α z ∧ ActiveSquare l k h θ α z := by
  obtain ⟨L,v⟩ := regimes
  refine ⟨L,?_⟩
  intro l o g b k
  obtain ⟨t,p,s,H,y⟩ := v l o g b k
  refine ⟨t,p,s,H,?_⟩
  intro h j θ a c
  filter_upwards [y h j θ a c] with α d
  refine ⟨d.1,?_⟩
  filter_upwards [d.2] with z e
  exact ⟨e.1,e.2.windows s,e.2.detected,e.2.active d.1⟩

#print axioms Regime.active
#print axioms active_squares

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
