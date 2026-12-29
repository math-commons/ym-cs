import PhaseNeighborhood
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexOrder ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison Real
noncomputable section
variable {M : Shape} {ι : Type} {J : ι → Laws M}

structure Family (J : ι → Laws M) where
  histories : ∀ i, ∃ (N : Shape) (β : ℝ) (k : ℤ) (K H d B : ℝ) (Q : Field M → ℝ),
    Tower N β k K H d (J i) Q B ∧ 0 ≤ K ∧ 0 ≤ H ∧ 0 < B ∧ 2*H ≤ B
  logs : ∀ V, energy V = 0 → Germ J V

theorem Family.sector (h : Family J) :
    ∃ S : ℝ, 0 < S ∧ ∀ i, Sector (align (J i)) (J i) S := by
  refine common_sector (fun i => ?_) h.logs
  obtain ⟨_,_,_,_,_,_,_,_,a,b,c,d,s⟩ := h.histories i
  exact a.close b c d s

/-- A reference and a target compared at the same physical cutoff.
The terminal density belongs to a fixed-grid family. -/
structure Trial {I R : Shape} (p : Budget) (N N' : Shape) (β : ℝ) (k : ℤ)
    (X₀ Y₀ : Laws I) (X Y : Laws M) (X' Y' : Laws R)
    (F B w b c : ℝ) (e : Local Y B p.v p.L p.K) (S A a : ℝ) where
  large : p.large β
  before : Path p (Laws.start N β k) (Laws.start N β k) (Laws.start N β k) β X₀ Y₀ F
  after : Path p (Laws.start N β k) X₀ Y₀ F X Y B
  constants : Constants e S A a
  target : Physical (Laws.start N' β k) X' Y'
  weight : 0 ≤ w
  pressure : Pressure (Laws.start N β k) (Laws.start N' β k) w c
  cover : Y'.loss 1 - w*Y₀.loss 1 ≤ w*b

/-- Uniform in the earlier integrations. No signed lower bound,
phase on the core, or energy moment is supplied as an input. -/
theorem Family.absolute (h : Family J) :
    ∃ S : ℝ, 0 < S ∧ ∀ A a : ℝ, 0 ≤ A → 0 < a →
      ∀ᶠ B : ℝ in atTop, ∀ {i : ι} {I R N N' : Shape} {p : Budget} {k : ℤ}
        {X₀ Y₀ : Laws I} {X : Laws M} {X' Y' : Laws R} {F β w b c q : ℝ}
        {e : Local (J i) B p.v p.L p.K},
      Trial p N N' β k X₀ Y₀ X (J i) X' Y' F B w b c e S A a →
      ∀ (m : Local Y' F (w*p.v) p.L (p.L*q)) (f : Test R),
        0 < ‖Z N' β k‖ ∧
        Y'.mass / ‖Z N' β k‖ ≤ exp (reportPrice p F B w b c q (e.penalty S)) ∧
        f.variation Y' / ‖Z N' β k‖ ≤ exp (reportPrice p F B w b c q (e.penalty S)) *
          (f.product (Laws.start N' β k) X')^((1-theta m.K m.t F)/2) := by
  obtain ⟨S,s,y⟩ := h.sector
  refine ⟨S,s,fun A a v u => ?_⟩
  filter_upwards [alignment_threshold (count M) v u s] with B d
  intro i I R N N' p k X₀ Y₀ X X' Y' F β w b c q e t m f
  have g := (t.after.continue_grid (t.before.from_start t.large)).1
  have z := d le_rfl g.large t.constants (y i)
  exact Reporting.mass ⟨t.large,t.before,t.after,z,t.target,t.weight,t.pressure,t.cover⟩ m f

end
end YMCS.Torus.Vacuum.Forest
