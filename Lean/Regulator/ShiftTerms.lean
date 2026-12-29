import MeshShift
import PrincipalDisk

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

variable {r : Mode M}

lemma neg_char {a b : ℂ} (h : u a = u b) : u (-a) = u (-b) := by
  have g (w : ℂ) : u (-w) = (u w)⁻¹ := by simp [u,Complex.exp_neg]
  rw [g,h,g]

lemma symbol_char {v w : Modes} (h : ∀ j, u (v j) = u (w j)) (n : ℕ) (i : Axis) :
    IntervalSymbol.symbol n v i = IntervalSymbol.symbol n w i := by
  simp only [IntervalSymbol.symbol,digit,h,fun j => neg_char (h j)]

lemma omega_char {v w : Modes} (h : ∀ j, u (v j) = u (w j)) :
    omega v = omega w := by
  simp only [omega,Datum.flip,h,fun j => neg_char (h j)]

lemma pair_shift (l : ℕ+) (k i : Axis) (q : Mode M)
    {a : Mode (fine l M)} (f : ∀ j, momenta a j = eps k j z / l.val)
    {p : Mode (fine l M)} (hp : p ∈ fiber l q) :
    coef l q k i (label l M p) z =
    Cells.symbol l M (p+a) i * conj (Cells.symbol l M (p+a) i) := by
  have g := shift_char q f hp
  have b (j : Axis) : conj (digit l.val (-momenta (p+a) j)) =
      digit l.val (- -momenta (p+a) j) := by
    simpa only [momenta,Complex.ofReal_neg] using conjugate_digit l.val (-freq (p+a) j)
  rw [coef,symbol_char g,symbol_char (v := fun j => -line l q k (label l M p) z j)
    (w := fun j => -momenta (p+a) j) (fun j => neg_char (g j))]
  simp only [actual_symbol,IntervalSymbol.symbol,map_div₀,map_natCast,map_mul,map_pow,map_prod,b]
  simp only [momenta,conjugate_digit]

theorem drift_shift (l : ℕ+) (q : Mode M) (h : Along r k z) (i : Axis) :
    drift l q k i z = Cells.noise l (q+r) i := by
  obtain ⟨a,e,f⟩ := h.root l
  rw [drift,noise,terms,shift_sum q e]
  change ∑ m ∈ (fiber l q).image (label l M), _ = _
  rw [sum_image (distinct l q)]
  exact sum_congr rfl fun p hp => by rw [mul_one,pair_shift _ _ _ _ f hp]

theorem bare_shift (l : ℕ+) (q : Mode M) (h : Along r k z) (i : Axis) :
    (∑ m ∈ (actual l q).labels, coef l q k i m z * (omega (line l q k m z))⁻¹) =
      Cells.bare l (q+r) i := by
  obtain ⟨a,e,f⟩ := h.root l
  rw [Cells.bare,terms,shift_sum q e]
  change ∑ m ∈ (fiber l q).image (label l M), _ = _
  rw [sum_image (distinct l q)]
  exact sum_congr rfl fun p hp => by rw [pair_shift _ _ _ _ f hp,omega_char (shift_char q f hp)]
end
end YMCS.Torus.Schur.Window
