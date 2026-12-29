import PairCap

/-!
# For a fixed product the eight-copy correction vanishes in large volume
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

lemma cap_bounded (s : Scalar l r) (h : Valid P) :
    ∃ H, ∀ᶠ n in atTop, cap l P n ≤ H := by
  obtain ⟨B,R,_,b⟩ := uniform_caps s h
  have v : Tendsto length atTop atTop := by
    unfold BoxControl.length
    exact ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop two_pos).atTop_div_const
      (by norm_num)
  refine ⟨√(√B),?_⟩
  filter_upwards [h.rooms,v.eventually (eventually_ge_atTop R)] with n q y
  haveI := BoxControl.fine_live
  have a := b (arm q.1) (arm q.1) (arm q.1) y y y
  have t : ‖FiniteRead.octet l P n‖ ≤ B :=
    le_of_tendsto (octet_limit l h q).norm (a.mono fun _ e => e univ)
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt t)

structure Schedule (l : ℕ) (E : ℕ → ℝ) : Prop where
  small : Tendsto E atTop (𝓝 0)
  bound : ∀ᶠ n in atTop, Bounds l n (E n)

theorem Schedule.loss (a : Schedule l E) (s : Scalar l r) (h : Valid P) :
    Tendsto (fun n => E n * cap l P n) atTop (𝓝 0) := by
  obtain ⟨B,b⟩ := cap_bounded s h
  have v := a.small.mul_const B
  rw [zero_mul] at v
  exact squeeze_zero' (a.bound.mono fun n t => mul_nonneg t.1 (cap_nn ..))
    ((a.bound.and b).mono fun _ t => mul_le_mul_of_nonneg_left t.2 t.1.1) v

lemma pair_grows (s : Scalar l r) (h : Valid P) :
    Tendsto (fun n => pairView l P (2*n)) atTop (𝓝 ‖InfiniteBox.gram l P P‖) := by
  have b : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n;omega) tendsto_id
  exact (((cube_limit s (pair_inj (upper h) (upper h))).comp b).const_mul
    (InfiniteBox.sign P)).norm

#print axioms cap_bounded
#print axioms Schedule.loss
#print axioms pair_grows

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
