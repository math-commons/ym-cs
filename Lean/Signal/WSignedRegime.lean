import WSignedSides
import WOffsetCubes
/-! Common scales for the continuum construction and the trial lower bound. -/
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

theorem trial_levels :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → ∀ k : ℕ,
      ∀ᶠ h : ℕ in atTop, ∀ M : Shape, Forest.Fold.roomier M (2*h) →
      Forest.count M ≤ 125*((2*h:ℕ):ℝ)^3 → (∀ j, (M j).val = 10*h) →
      ∀ᶠ α : ℝ in 𝓝[>] 0, ∀ᶠ z : ℝ in 𝓝[>] 0, Tested l M h k α z := by
  obtain ⟨_,_,L,_,_,v⟩ := common_window (τ:=1) zero_lt_one
  refine ⟨L,?_⟩
  intro l odd high cap k
  obtain ⟨_,_,_,_,all⟩ := v l odd high cap
  have g : YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.NearZero (fun _ _ => True) :=
    ⟨1,zero_lt_one,fun _ _ _ => ⟨1,zero_lt_one,fun _ _ _ => trivial⟩⟩
  obtain ⟨_,_,_,_,_,w⟩ := all 2 (by decide) (1/4) (by norm_num) le_rfl _ g k
  exact w.test_boxes zero_lt_one rfl 125

def Regime (l : ℕ+) (k : ℕ) (h : ℕ+) (t θ α z : ℝ) :=
  Profile.Setup l (Profile.cube h) h.val (10*h.val/z) k t θ ∧
    Tested l (Profile.cube h) h.val k α z

theorem regimes :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → ∀ k : ℕ,
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ H : ℕ, ∀ h : ℕ+, H ≤ h.val →
      ∀ θ : ℝ, 0 < θ → θ < 1 →
        ∀ᶠ α : ℝ in 𝓝[>] 0, 10*α ∈ Set.Ioc (0:ℝ) t ∧
          ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧ Regime l k h t θ α z := by
  obtain ⟨L,y⟩ := all_periods
  obtain ⟨K,x⟩ := trial_levels
  refine ⟨max L K,?_⟩
  intro l odd high large k
  obtain ⟨a,b⟩ := max_lt_iff.mp large
  obtain ⟨t,p,q,r⟩ := y l odd high a k
  obtain ⟨H,g⟩ := eventually_atTop.mp ((r 125).and (x l odd high b k))
  refine ⟨t,p,q,H,?_⟩
  intro h j θ u v
  obtain ⟨ready,f⟩ := g _ j
  have s := ready (Profile.cube h) (cube_even h) (cube_room h) (cube_count h) θ u v
  have e := f (Profile.cube h) (cube_room h) (cube_count h) (cube_length h)
  filter_upwards [e,small_product 10 p,self_mem_nhdsWithin] with α m ht hα
  refine ⟨⟨mul_pos (by norm_num) hα,ht.le⟩,?_⟩
  filter_upwards [m,(coupling_grows h.pos).eventually s,self_mem_nhdsWithin] with z b c z₀
  exact ⟨z₀,c,b⟩

#print axioms regimes

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
