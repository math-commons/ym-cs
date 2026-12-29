import PairTimeSites

/-!
# A two-period increment controlled by a half-period observation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

def value (l : ℕ) (P : Plan m) (a b c : ℕ) (w : Mesh 1) :=
  ‖observation l P a b c mirror w‖

lemma mesh (a b l : ℕ) (i : 0 < n) (h : Safe P n w)
    (h₁ : Safe P (2*n) w) (h₂ : Safe P (4*n) w) :
    (value l P a b (2*n) w - value l P a b (4*n) w)^2 ≤
      toll l a b n (2*n) w * quoted l a b (2*n) (4*n) w * value l P a b n w ^ 2 := by
  have g := cut_sum w i (show n < 4*n by omega)
  rw [show 4*n-n=3*n by omega] at g
  have q := double_cut w (by omega : 0 < 3*n)
  have j (d : ℕ) (e : Safe P d w) (k) :
      Together (a:=full w a) (b:=full w b) (r:=cut w n) (t:=cut w d)
        (nodes (dim3 w a b n) w P k) (nodes (dim3 w a b d) w P k) :=
    ⟨rfl,rfl,(h.top a b k).trans (e.top a b k).symm⟩
  rw [toll,quoted,show 2*(4*n)-2*n = 2*(3*n) by omega,show 2*n-n=n by omega]
  exact placed (double_cut w i) g q (j _ h₁) (j _ h₂) (h.margin a b) w l P.labels

lemma time_step (p : 1 ≤ J) (f : 0 ≤ ε) (i : 0 < n)
    (h : Safe P n w) (h₁ : Safe P (2*n) w) (h₂ : Safe P (4*n) w)
    (u : toll l a b n (2*n) w ≤ J^2)
    (c : |quoted l a b (2*n) (4*n) w| ≤ ε)
    (b₀ : value l P a b n w ≤ H^2) :
    |value l P a b (2*n) w - value l P a b (4*n) w| ≤ J * √ε * H^2 := by
  have j := zero_le_one.trans p
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt f]
  have g := (factor_pos (held w) l (full w a) (full w b) (cut w n)
    (cut w (2*n-n)) (cut w (2*n))).le
  refine (mesh a b l i h h₁ h₂).trans (mul_le_mul ?_
    (pow_le_pow_left₀ (norm_nonneg _) b₀ _) (sq_nonneg _) (by positivity))
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans c) g).trans
    (mul_le_mul_of_nonneg_right u f)

#print axioms mesh
#print axioms time_step

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
