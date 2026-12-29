import WilsonProfileStrong
/-!
# Strong convergence of the complex uncut ratio in physical time, including both contacts
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}


def sampled (l : ℕ+) (M : Shape) (h : ℕ) (β : ℝ) (k : ℕ) (s : ℝ) (n : ℕ) (q : ℝ) :=
  normalized (levelβ l β n) k (squareAt l M h s n) ⌊q * span (lattice l M) n⌋

theorem pairLimit.L1 {φ : ℕ → ℕ} {G : ℝ → ℝ} (u : Setup l M h β k t θ)
    (d : StrictMono φ) (g : s ∈ Set.Ioc (0:ℝ) t) (p : pairLimit l M h β k s θ φ G) :
    IntegrableOn G (Set.Ioo 0 1) ∧ Tendsto
      (fun i => ∫ q in Set.Ioo (0:ℝ) 1, ‖sampled l M h β k s (φ i) q - (G q:ℂ)‖)
        atTop (𝓝 0) := by
  have v := ((u.fixed g).pull d.tendsto_atTop).prices
  refine ⟨p.2.integrable v u.small,(p.2.strong v u.small).congr ?_⟩
  intro i
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro q y
  have r := floor_fits (show 0 < span (lattice l M) (φ i) from
    (lattice l M (φ i) 2).pos) y
  dsimp only
  rw [sampled,normAt_eq (u:=⌊q * span (lattice l M) (φ i)⌋) (squareAt l M h s (φ i)) (even_finer u.even (φ i) l) (levelβ_ge u.large _ _) r.1 r.2,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rfl

#print axioms sampled
#print axioms pairLimit.L1
end YMCS.Torus.WilsonLoop.Profile
