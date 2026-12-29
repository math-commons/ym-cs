import SequenceAll
import SequenceGrid
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Vacuum.Slice.Continuation.Combined.Axial
open RegularCover
variable {τ γ D D' V d : ℝ} {H : ℝ → ℝ} {p : Setup l τ k}

variable {a : ℕ → ℝ} {φ : ℕ → ℕ} {B : ℝ} {u : ℕ → ℝ} {n : ℕ → ℕ}

lemma Calendar.measures (c : Calendar l a g u n B) (p : ∀ i, 0 < a i) (q : 0 < g)
    (L : Period) :
    ShortTrace.RatioLimit l (n ∘ Prod.fst) Prod.snd (boxes a L) (fun j => L j*(B*g/4)) := by
  have d := ((c.2.1.comp (grows p L)).mul_const g).div_const 4
  have z := (tendsto_pi_nhds.mp (global_size a L).snd_nhds)
  intro j
  refine ((z j).mul d).congr fun x => ?_
  have m : u (x.1) = (4/(a (x.1)*g))/(l.val:ℝ)^(n (x.1)) := by
    rw [c.2.2.2]
    field_simp
  change a x.1 * _ * (u (x.1)*g/4) = _ / (l.val:ℝ)^(n (x.1))
  rw [m]
  have := p x.1
  field_simp

end
end YMCS.Torus.ObservationGrid
