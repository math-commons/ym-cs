import WModeAverage
import WOffsetWeights
/-! Grid and continuum half-period translations of a real spatial window. -/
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
variable {β θ c : ℝ} {a : ℕ} {t u : ℤ}

def halfSite (N : Shape) : Plane.Base N :=
  (↑((N 0).val/2),0)

lemma doubled (p : EvenBox N) : halfSite N + halfSite N = 0 := by
  obtain ⟨n,e⟩ := p 0
  unfold endIndex at e
  have u : (N 0).val/2 + (N 0).val/2 = (N 0).val := by omega
  apply Prod.ext
  · change (↑((N 0).val/2):ZMod (N 0).val) + ↑((N 0).val/2) = 0
    rw [← Nat.cast_add,u,ZMod.natCast_self]
  exact zero_add _

lemma chart_half (p : EvenBox N) : chart N (halfSite N) = half := by
  obtain ⟨n,e⟩ := p 0
  unfold endIndex at e
  have u : 2*((N 0).val/2) = (N 0).val := by omega
  have v : 2*(((N 0).val/2:ℕ):ℝ) = ((N 0).val:ℝ) := by exact_mod_cast u
  have w : (0:ℝ) < (N 0).val := by exact_mod_cast (N 0).pos
  apply Prod.ext
  · change ZMod.toAddCircle (↑((N 0).val/2):ZMod (N 0).val) = (↑(1/2:ℝ):UnitAddCircle)
    rw [ZMod.toAddCircle_apply,ZMod.val_natCast_of_lt (by omega)]
    apply congrArg (fun t : ℝ => (t:UnitAddCircle))
    exact (div_eq_iff w.ne').mpr (by linarith only [v])
  exact map_zero _

def localTest (f : Bump) : C(Area,ℂ) := f.window.val

lemma contrast_bound (f : Bump) (x : Area) : ‖contrast (localTest f) x‖ ≤ 1 := by
  change ‖(f.fn x:ℂ) - (f.fn (x+half):ℂ)‖ ≤ 1
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [f.nonneg x,f.nonneg (x+half),f.upper x,f.upper (x+half)]

def signed (f : Bump) (N : Shape) (x : Plane.Base N) :=
  f.price N x - f.price N (x+halfSite N)

lemma true_weights (f : Bump) (p : EvenBox N) (x : Plane.Base N) :
    weights N (contrast (localTest f)) x = (signed f N x:ℂ) := by
  rw [weights,contrast,← chart_half p,← map_add,sub_div,signed,Complex.ofReal_sub,
    ← f.price_complex,← f.price_complex]
  rfl

#print axioms true_weights
#print axioms contrast_bound

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
