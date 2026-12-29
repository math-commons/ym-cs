import TorusAbsolute
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison Real
noncomputable section
variable {M N : Shape} {W : Laws N} {X Y : Laws M} {p : Budget}
    {S A a B F : ℝ} {ζ : ℂ} {e : Local Y B p.v p.L p.K}
open Cells
variable {l : ℕ+} {J : Laws (fine l M)} {D : Window l M} {τ t r n C w : ℝ}

inductive Quantity where
  | signed
  | loss

def Quantity.value (o : Quantity) (Y : Laws M) :=
  match o with
  | .signed => log ‖Y.a 1‖
  | .loss => Y.loss 1

/-- One change of the scalar read on the true identity fiber. -/
structure CenterRead (J : Laws (fine l M)) (D : Window l M) (s : ℝ) where
  P : Field (fine l M) → ℝ
  τ : ℝ
  t : ℝ
  r : ℝ
  tp : 0 < t
  rp : 0 < r
  heat_eq : heat τ t = s
  H : Form (Slice.bare l M τ P 1 1)
  ν : Measure Colour.Triple
  additive : ν.IsAddHaarMeasure
  id : Identifies D H t r
  live : J.live 1
  z : Triple
  signed : Complex.exp z.a = relative ν H t r J.a
  pure : Complex.exp z.e = relative ν H t r (ec J)
  paired : Complex.exp z.p = relative ν H t r (pc J)

namespace CenterRead
variable {s : ℝ} (a : CenterRead J D s)

def cost (o : Quantity) :=
  match o with
  | .signed => log (Comparison.common a.ν a.H a.t a.r) + a.z.a.re
  | .loss => a.z.diff

theorem read (h : 0 ≤ s) (g : J.good) (f : J.Regular) (o : Quantity) :
    o.value (J.out D.cut h) = o.value J + a.cost o := by
  haveI := a.additive
  have b : 0 ≤ heat a.τ a.t := a.heat_eq.symm ▸ h
  have y : J.out D.cut h = J.out D.cut b := by simp only [a.heat_eq]
  rw [y]
  cases o with
  | loss =>
    have u : Measured J D a.P a.τ a.t a.r 1 1 a.z :=
      ⟨a.live,a.H,a.ν,a.additive,a.id,a.signed,a.pure,a.paired⟩
    exact (u.actual a.tp a.rp b f g).2
  | signed =>
    have j := a.id.absolute a.H a.ν a.tp a.rp f.a a.live.1
    rw [← a.signed] at j
    have c := common_pos a.H a.ν a.tp a.rp
    have x := norm_pos_iff.mpr a.live.1
    change log ‖D.cut.applyK (heat a.τ a.t) J.a 1‖ = log ‖J.a 1‖ +
      (log (Comparison.common a.ν a.H a.t a.r) + a.z.a.re)
    rw [j,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos c,Complex.norm_exp,
      log_mul (mul_pos c x).ne' (exp_pos _).ne',log_mul c.ne' x.ne',log_exp]
    ring

end CenterRead

end
end YMCS.Torus.Vacuum.Forest
