import CloverPositive
import CloverWindow
/-! Gram forms expressed exclusively through the ordinary marked moments. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Half Reversal Bridge.Plane
open scoped ComplexConjugate ComplexOrder
namespace LinkRP
variable {r : ℕ}

variable {ι J : Type} [Fintype ι]

lemma sum_mean (β : ℝ) (k : ℤ) (F : ι → Field N → ℂ) (h : ∀ i, Continuous (F i)) :
    (∑ i, expectation β k (F i)) = expectation β k (fun U => ∑ i, F i U) := by
  have hi (i : ι) (_ : i ∈ (univ : Finset ι)) :
      Integrable (fun U => density β k U * F i U) (prior N) :=
    Continuous.integrable_of_hasCompactSupport ((density_continuous _ _).mul (h i))
      (.of_compactSpace _)
  simp only [expectation,Finset.mul_sum]
  rw [integral_finsetSum _ hi,Finset.sum_div]

def signs (p : Fin n → Label) : ℂ := ∏ j, parity 2 (p j)
def weight (c : ι → ℂ) {d : ι → ℕ} (p : ∀ i, Fin (d i) → Label) (i j : ι) : ℂ :=
  c i * conj (c j) * signs (p j)

theorem gram (hg : 0 < g) (k : ℤ) (d : ι → ℕ) (p : ∀ i, Fin (d i) → Label)
    (f : ∀ i, Fin (d i) → J) (c : ι → ℂ) (w : Window R J) :
    0 ≤ ∑ i, ∑ j, weight c p i j *
      reading g k (Fin.append (p i) (p j)) (observe (f i) (f j) w) := by
  let a := w.grid.a
  let b := beta g a
  let m := w.grid.ref
  let x (i : ι) (s : Fin (d i)) := w.node (f i s)
  let P (i j : ι) (U : Field w.grid.sides) :=
    (∏ s, Q a b k m (p i s) (x i s) U) * ∏ t, Q a b k m (p j t) (reflectSite (x j t)) U
  let G (i j : ι) (U : Field w.grid.sides) := weight c p i j * P i j U
  have hc (i j : ι) : Continuous (G i j) :=
    continuous_const.mul ((continuous_finsetProd _ fun s _ =>
      ((Y_continuous b (x i s) (p i s)).sub continuous_const).div_const _).mul
      (continuous_finsetProd _ fun t _ =>
      ((Y_continuous b (reflectSite (x j t)) (p j t)).sub continuous_const).div_const _))
  have entry (i j : ι) : weight c p i j *
      reading g k (Fin.append (p i) (p j)) (observe (f i) (f j) w) =
        expectation b k (G i j) := by
    unfold G
    rw [factor_out]
    simp only [reading,moment,observe,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
      Function.comp_apply]
    rfl
  have row (i : ι) := sum_mean b k (G i) (hc i)
  simp only [entry,row]
  rw [sum_mean b k _ (fun i => continuous_finsetSum _ (fun j _ => hc i j))]
  have hb : 0 ≤ b := by
    have ha : 0 < a := w.grid.pos
    unfold b beta
    positivity
  have t := polynomial w.even hb a k m d p x c (fun i s => w.inside (f i s))
  refine t.trans_eq (congrArg (expectation b k) (funext fun U => ?_))
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,Finset.prod_mul_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold G weight P signs
  ring

end LinkRP

end YMCS.Marked
end
