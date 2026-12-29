import FlowCalculus
/-!
# A quantitative comparison across a microscopic change of the physical scale
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}

def localScale (k : ℤ) (n m j : ℕ) (x : ℝ) :=
  base j * delta k n m j (base j * x)

theorem tiny (u : suitable (unitBox n m j 1) j) (v : suitable (unitBox n m j 2) j)
    (p : Prices 1 D) (h : x ∈ Set.Icc (1:ℝ) 2) (k : ℤ)
    (a : 0 < δ) (z : δ / size n m j ≤ 1/2) :
    ∃ y ∈ Set.Icc (1:ℝ) 2, |y-x| = δ / size n m j ∧
      2 * |localScale k n m j x| * δ ≤
        |logRatio k n m j y - logRatio k n m j x| + bound k D * δ^2 := by
  have t := size_pos n m j
  obtain ⟨y,l,r,w⟩ := estimate (fun _ e => first k n m j e)
    (fun _ e _ d => grad_bound u v p e d k) (mul_nonneg (bound_pos _ _).le (sq_nonneg _))
    h (div_pos a t) z
  refine ⟨y,l,r,?_⟩
  rw [grad_eq,abs_mul,abs_of_pos (mul_pos two_pos t)] at w
  have g : 2*size n m j * |localScale k n m j x| * (δ/size n m j) =
      2 * |localScale k n m j x| * δ := by field_simp
  have y' : bound k D * size n m j ^ 2 * (δ / size n m j) ^ 2 = bound k D * δ^2 := by
    field_simp
  exact g.ge.trans (w.trans_eq (by rw [y']))

variable {I : Type} {f : Filter I} {J : I → ℕ} {X : I → ℝ}

def shapeValue (P : Period → ℝ) (n m : ℕ) (x : ℝ) :=
  log (Thin.reading (Five.box P (2 / x * scale (regularGrid m) n)) (aspect n))

theorem path_limit (p : Candidate 1 l P) (n m : ℕ) (a : Tendsto J f atTop)
    (w : ∀ i, X i ∈ Set.Icc (1:ℝ) 2) (u : Tendsto X f (𝓝 x)) (h : x ∈ Set.Icc (1:ℝ) 2) :
    Tendsto (fun i => logRatio l n m (J i) (X i)) f (𝓝 (shapeValue P n m x)) := by
  have v := zero_lt_one.trans_le h.1
  have t : Tendsto (fun i => dilation (J i) (base (J i)*X i)) f (𝓝 (2 / x)) := by
    refine (tendsto_const_nhds.div u v.ne').congr fun i => ?_
    unfold dilation
    have z := base_pos (J i)
    field_simp
    rfl
  have q := (Thin.raw_limit p one_pos one_pos (mul_pos (div_pos two_pos v)
    (scale_pos (regularGrid m) n)) (aspect_pos n)).comp
      (moving n m (J:=J) (b:=fun i => base (J i)*X i) (fun i => rel _ (w i)) a t)
  refine (q.log (exp_pos _).ne').congr fun i => ?_
  rw [Function.comp_apply,exact_value,Real.log_exp]
  rfl

#print axioms tiny
#print axioms path_limit

end YMCS.Marked.FiniteLevel.Flow
