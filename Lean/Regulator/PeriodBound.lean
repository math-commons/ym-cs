import PeriodPanel
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.Bridge.Chart
noncomputable section
open Vacuum.Forest Vacuum.Forest.Coupling
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {M N D H : Shape} {r n : ℕ} {δ : ℝ} {z : Shape → ℝ}

lemma Readable.modulus (h : Readable z) (f : Full (r+1) D) (d : Half (r+1) H)
    (u : 0 ≤ δ) (b : Between (r+1) δ M N) :
    |unitP (r+1) z M - unitP (r+1) z N| ≤ 3*δ*(2*log (z H)-log (z D)) := by
  obtain ⟨W,e⟩ := h r
  have k := W.grid.three_close u (b.strip 2) (b.strip 0) (b.strip 1)
    (units_mesh (b 2).1) (units_mesh (b 0).1) (units_mesh (b 1).1)
    (units_mesh ((b 2).1.trans (b 2).2.1)) (units_mesh ((b 0).1.trans (b 0).2.1))
    (units_mesh ((b 1).1.trans (b 1).2.1))
  rwa [readP W e M,readP W e N,readSurplus W e f d] at k

/-- The scale of the modulus is a physical trace ratio. In particular
it is unchanged by multiplying each trace by exp(c times the site count). -/
theorem HeatLimit.modulus (h : HeatLimit z) (a : 0 < n)
    (f : Full n D) (d : Half n H)
    (u : 0 ≤ δ) (b : Between n δ M N) :
    |unitP n z M - unitP n z N| ≤ 3*δ*(2*log (z H)-log (z D)) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨p,w,q,t⟩ := h
    have m (M : Shape) := (t M).log (p M).ne'
    have v (M : Shape) : Tendsto (fun j => unitP (n+1) (w j) M)
        atTop (𝓝 (unitP (n+1) z M)) := ((m M).div_const _).const_mul _
    exact le_of_tendsto_of_tendsto (((v M).sub (v N)).abs)
      ((((m H).const_mul 2).sub (m D)).const_mul _)
      (Eventually.of_forall fun j => (q j).modulus f d u b)

end
end YMCS.Torus.Bridge.Chart
