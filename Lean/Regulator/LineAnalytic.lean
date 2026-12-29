import NonprincipalCost

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

def coef (l : ℕ+) (q : Mode M) (k i : Axis) (m : Index) (z : ℂ) :=
  IntervalSymbol.symbol l.val (line l q k m z) i *
    IntervalSymbol.symbol l.val (fun j => -line l q k m z j) i

def drift (l : ℕ+) (q : Mode M) (k i : Axis) (z : ℂ) :=
  ∑ m ∈ (actual l q).labels, coef l q k i m z

theorem diff_line (l : ℕ+) (q : Mode M) (k i : Axis) (m : Index) (z : ℂ) :
    DifferentiableAt ℂ (fun a => line l q k m a i) z :=
  (differentiableAt_const _).add ((eps_diff _ _ _).div_const _)

theorem diff_symbol (v : ℂ → Modes) (a : ∀ j, DifferentiableAt ℂ (fun z => v z j) z)
    (n : ℕ) (i : Axis) :
    DifferentiableAt ℂ (fun z => IntervalSymbol.symbol n (v z) i) z := by
  unfold IntervalSymbol.symbol digit AliasStrip.u
  fun_prop

theorem diff_coef (l : ℕ+) (q : Mode M) (k i : Axis) (m : Index) (z : ℂ) :
    DifferentiableAt ℂ (coef l q k i m) z :=
  (diff_symbol (line l q k m) (fun j => diff_line _ _ _ j m z) l.val i).mul
    (diff_symbol (fun a j => -line l q k m a j)
      (fun j => (diff_line _ _ _ j m z).neg) l.val i)

theorem diff_omega (l : ℕ+) (q : Mode M) (k : Axis) (m : Index) (z : ℂ) :
    DifferentiableAt ℂ (fun a => IntervalSymbol.omega (line l q k m a)) z := by
  have e (j) := diff_line l q k j m z
  unfold IntervalSymbol.omega AliasStrip.t
  fun_prop

theorem diff_bare (l : ℕ+) (q : Mode M) (k i : Axis) (hz : ‖z‖ ≤ 1/16) :
    DifferentiableAt ℂ (bareTail l q k i) z := by
  apply DifferentiableAt.fun_sum
  intro m hm
  obtain ⟨b,e⟩ := mem_erase.mp hm
  exact (diff_coef l q k i m z).mul
    ((diff_omega l q k m z).inv (off_pole b (shifted_chart l q k hz e)))

theorem diff_drift (l : ℕ+) (q : Mode M) (k i : Axis) (z : ℂ) :
    DifferentiableAt ℂ (drift l q k i) z :=
  DifferentiableAt.fun_sum (fun m _ => diff_coef l q k i m z)

end
end YMCS.Torus.Schur.Window
