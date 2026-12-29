import TwoReferences
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison Real
noncomputable section
variable {M N : Shape} {W : Laws N} {X Y : Laws M} {p : Budget}
    {S A a B F : ℝ} {ζ : ℂ} {e : Local Y B p.v p.L p.K}
variable {M₁ N₁ N' : Shape} {W₁ : Laws N₁} {X₁ Y₁ : Laws M₁} {W' : Laws N'}
    {p₁ : Budget} {e₁ : Local Y₁ B p₁.v p₁.L p₁.K} {ζ₁ : ℂ} {S₁ w b c : ℝ}
variable {I R : Shape} {X₀ Y₀ : Laws I} {X' Y' : Laws R} {β q : ℝ} {k : ℤ}

variable {ι ι₁ : Type} {J : ι → Laws M} {J₁ : ι₁ → Laws M₁}

/-- Two fixed terminal shapes, the common cutoff and an arbitrary
target. The price does not depend on the number of integrations.
Only the heat trace realizations, common patch rows and input data
of the two real inductions are used, as specified by TwoRefs. -/
theorem Family.boxes (h : Family J) (g : Family J₁) :
    ∃ S S₁ : ℝ, 0 < S ∧ 0 < S₁ ∧ ∀ A a : ℝ, 0 ≤ A → 0 < a →
      ∀ᶠ B : ℝ in atTop, ∀ {i : ι} {i₁ : ι₁} {I R N N₁ N' : Shape}
        {p p₁ : Budget} {k : ℤ} {X₀ Y₀ : Laws I} {X : Laws M} {X₁ : Laws M₁}
        {X' Y' : Laws R} {F β w q : ℝ}
        {e : Local (J i) B p.v p.L p.K} {e₁ : Local (J₁ i₁) B p₁.v p₁.L p₁.K},
      TwoRefs p p₁ N N₁ N' β k X₀ Y₀ X (J i) X₁ (J₁ i₁) X' Y' F B w e e₁ S S₁ A a →
      ∀ (m : Local Y' F (w*p.v) p.L (p.L*q)) (f : Test R),
        0 < ‖Z N' β k‖ ∧
        Y'.mass / ‖Z N' β k‖ ≤ exp (absolutePrice p F B w q A) ∧
        f.variation Y' / ‖Z N' β k‖ ≤ exp (absolutePrice p F B w q A) *
          (f.product (Laws.start N' β k) X')^((1-theta m.K m.t F)/2) := by
  obtain ⟨S,s,y⟩ := h.sector
  obtain ⟨T,t,z⟩ := g.sector
  refine ⟨S,T,s,t,fun A a v u => ?_⟩
  filter_upwards [alignment_threshold (count M) v u s,
    alignment_threshold (count M₁) v u t] with B d r
  intro i j I R N N₁ N' p p₁ k X₀ Y₀ X X₁ X' Y' F β w q e e₁ l m f
  have b := (l.after.continue_grid (l.before.from_start l.large)).1.large
  have c := (l.half.from_start l.other).large
  exact l.stop (d le_rfl b l.main (y i)) (r le_rfl c l.short (z j)) m f

end
end YMCS.Torus.Vacuum.Forest
