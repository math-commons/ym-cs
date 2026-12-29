import PairTriple

/-!
# Uniform padding for all intermediate rectangular bases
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

def Pay (l : ℕ) (J : ℝ) := ∀ᶠ n : ℕ in atTop,
  ∀ a b c, n ≤ a → a ≤ 4*n → n ≤ b → b ≤ 4*n → n ≤ c → c ≤ 2*n →
    ∀ᶠ w in BoxControl.fine, toll l a b c (2*c) w ≤ J^2

theorem pay (s : Scalar l r) : ∃ K, 1 ≤ K ∧ Pay l K := by
  obtain ⟨P,z,d,μ,f,p,_,v,g⟩ := s
  have h : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const two_pos
  have y := ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith : -(μ/2) < 0))).const_mul (pref d))
  rw [mul_zero] at y
  have t : Tendsto (small d μ) atTop (𝓝 0) := y.congr fun n => by
    rw [small,← exp_nat_mul];congr 2;ring
  have k : (1:ℝ) ≤ d := by exact_mod_cast p
  refine ⟨3*(d:ℝ),by linarith,?_⟩
  filter_upwards [h.eventually (g 40),t.eventually (gt_mem_nhds
    (by linarith : 0 < (d:ℝ)/2)),eventually_ge_atTop 1] with n u e m
  intro a b c x X y Y h₁ h₂
  have w := toll_limit f (by omega : 0 < a) (by omega : 0 < b) (by omega : 0 < c) (by omega : c < 2*c)
  refine (w.eventually (gt_mem_nhds ?_)).mono fun _ q => le_of_lt q
  rw [bill_ratio _ _ _ (by omega) z]
  have L := Padding.window x (by omega)
  have M := Padding.window y (by omega)
  exact ratio_bound k e.le (u _ (Padding.window h₁ (by omega)) _ L _ M)
    (u _ (Padding.window (by omega) (by omega)) _ L _ M) (u _ (Padding.window (by omega) (by omega)) _ L _ M)

#print axioms pay

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
