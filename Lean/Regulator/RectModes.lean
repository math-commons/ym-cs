import RectMarked
import RectKernel
import DoubleModes
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
open YMCS.HighForm

theorem Rect.modes (a : Rect M N) (l : ℕ+) :
    ∃ e : Slice.Free l N ≃ Slice.Free l M × (a.finer l).Sheets, ∀ i, (e i).1 = a.slot i := by
  obtain ⟨p,t⟩ := (a.finer l).equiv
  let f : Slice.Free l N → Slice.Free l M × (a.finer l).Sheets :=
    fun i => (a.slot i,(p i.val.1).2)
  have b : Function.Bijective f := by
    constructor
    · intro i j h
      have g := congrArg Subtype.val (Prod.mk.inj h).1
      apply Subtype.ext
      apply Prod.ext
      · apply p.injective
        apply Prod.ext
        · rw [t,t]
          exact congrArg Prod.fst g
        · exact (Prod.mk.inj h).2
      · have a₁ := congrArg Prod.snd g
        exact a₁
    · rintro ⟨i,q⟩
      obtain ⟨y,w⟩ := p.surjective (i.val.1,q)
      have u : (a.finer l).project y = i.val.1 := by rw [← t,w]
      have z : ¬ Slice.marked l N (y,i.val.2) := by
        rw [← a.marked,u,Prod.mk.eta]
        exact i.property
      refine ⟨⟨(y,i.val.2),z⟩,Prod.ext (Subtype.ext (Prod.ext u rfl)) ?_⟩
      have a₁ := congrArg Prod.snd w
      exact a₁
  exact ⟨Equiv.ofBijective f b,fun _ => rfl⟩

def Rect.diagonalMap (a : Rect M N) (l : ℕ+) : Space2 l M →ₗ[ℝ] Space2 l N where
  toFun x := WithLp.toLp 2 (x.ofLp ∘ a.slot)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Rect.bare (a : Rect M N) {A : Field (fine l M) → ℝ}
    {D : Field (fine l N) → ℝ} (U : Field (fine l M)) (V : Field M)
    (h : ∀ᶠ x in 𝓝 (0 : Space2 l M),
      D ((a.finer l).copy (Slice.displace l M U x.ofLp)) =
        a.degree*A (Slice.displace l M U x.ofLp)) :
    ∀ᶠ x in 𝓝 (0 : Space2 l M),
      Slice.bare l N τ D (a.copy V) ((a.finer l).copy U) (a.diagonalMap l x) =
        a.degree*Slice.bare l M τ A V U x := by
  filter_upwards [h] with x w
  rw [Slice.bare,Slice.bare,show (a.diagonalMap l x).ofLp = x.ofLp ∘ a.slot from rfl,
    a.displace,w,a.distance]
  ring

end Repeated

end
end YMCS.Torus.Vacuum.Forest
