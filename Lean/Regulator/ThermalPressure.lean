import ThermalCount
import BoxSpectrum
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison Real
noncomputable section
variable {M N : Shape} {W : Laws N} {X Y : Laws M} {p : Budget}
    {S A a B F : ℝ} {ζ : ℂ} {e : Local Y B p.v p.L p.K}
variable {M₁ N₁ N' : Shape} {W₁ : Laws N₁} {X₁ Y₁ : Laws M₁} {W' : Laws N'}
    {p₁ : Budget} {e₁ : Local Y₁ B p₁.v p₁.L p₁.K} {ζ₁ : ℂ} {S₁ w b c : ℝ}

structure Spectra (W : Laws N) (W₁ : Laws N₁) (W' : Laws N') (w : ℝ) where
  signed : BoxSpectrum ‖W₁.trace‖ ‖W.trace‖ ‖W'.trace‖ w
  empty : BoxSpectrum W₁.zE W.zE W'.zE w
  paired : BoxSpectrum W₁.zP W.zP W'.zP w

/-- All spectra concern the original boxes. Only the physical signed
center needs a comparison between the two terminal boxes. -/
theorem Spectra.pressure (d : Spectra W W₁ W' w)
    (j : Grid p W X Y B) (z : Alignment p e ζ S)
    (j₁ : Grid p₁ W₁ X₁ Y₁ B) (z₁ : Alignment p₁ e₁ ζ₁ S₁)
    (v : count M = 2*count M₁)
    (u : 2*log ‖Y₁.a 1‖ - log ‖Y.a 1‖ ≤ b) :
    0 ≤ w ∧ Comparison.Pressure W W' w (countPrice e e₁ S b + 15/2*log B) := by
  have x := (z.calibrate j).1
  exact ⟨(d.signed.control x).2.1.le,d.empty.power j.positive.1,
    d.paired.power j.positive.2,d.signed.price x (count_bound j z j₁ z₁ v u)⟩


end
end YMCS.Torus.Vacuum.Forest
