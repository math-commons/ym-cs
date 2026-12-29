import PairUniform

/-!
# The pair comparison with a single fixed octet on a torus of any size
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

open Elementary (atom upright mixed diagonal signal mixed_sign diagonal_sign)
variable {p₀ : Label} {τ : ℝ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}

variable {c₀ : Span}

def source (l : ℕ) (c : Span) (P : Plan m) := √(√‖free_octet l P c‖)

lemma source_four (l : ℕ) (c : Span) (P : Plan m) :
    source l c P ^ 4 = ‖free_octet l P c‖ := by
  rw [source,show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (norm_nonneg _)]

lemma Carries.cap_le (b : Carries l c₀ K n) (h : Valid P) (q : Free.Fits P c₀) :
    Room P n ∧ cap l P n ≤ K^2 * source l c₀ P := by
  haveI := BoxControl.fine_live
  have a (x : ℝ) (u : √(source l c₀ P) < x) : Room P n ∧ cap l P n ≤ K^2 * x^2 := by
    have y := pow_lt_pow_left₀ u (Real.sqrt_nonneg _) (by decide : (8:ℕ) ≠ 0)
    have z : 0 ≤ source l c₀ P := Real.sqrt_nonneg _
    rw [show 8=2*4 by decide,pow_mul,Real.sq_sqrt z,source_four] at y
    have t := (free_octet_limit l h q).norm.eventually (ge_mem_nhds y)
    obtain ⟨i,g⟩ := b q ((Real.sqrt_nonneg _).trans u.le) t
    refine ⟨i,(pow_le_pow_iff_left₀ (cap_nn ..) (by positivity) (by decide : 4 ≠ 0)).mp ?_⟩
    rw [cap_power,← mul_pow,← pow_mul]
    exact le_of_tendsto (octet_limit l h i).norm g
  have y : Tendsto id (𝓝[>] (√(source l c₀ P))) (𝓝 (√(source l c₀ P))) := nhdsWithin_le_nhds
  have v := (y.pow 2).const_mul (K^2)
  rw [Real.sq_sqrt (show 0 ≤ source l c₀ P from Real.sqrt_nonneg _)] at v
  refine ⟨(a _ (lt_add_one _)).1,ge_of_tendsto v ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x p
  exact (a x p).2

def Controls (l : ℕ) (c : Span) (n : ℕ) (ε : ℝ) :=
  0 ≤ ε ∧ ∀ {m} {P : Plan m}, Valid P → Free.Fits P c →
    |pairView l P (2*n) - ‖InfiniteBox.gram l P P‖| ≤ ε * source l c P

theorem fixed (s : Scalar l r) (c : Span) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Controls l c n (E n) := by
  obtain ⟨K,_,a⟩ := carries s c
  obtain ⟨E,v,b⟩ := uniform s
  refine ⟨fun n => E n*K^2,by simpa only [zero_mul] using v.mul_const (K^2),?_⟩
  filter_upwards [a,b] with n y z
  refine ⟨mul_nonneg z.1 (sq_nonneg _),?_⟩
  intro m P h q
  obtain ⟨i,j⟩ := y.cap_le h q
  rw [mul_assoc]
  exact (z.2 h i).trans (mul_le_mul_of_nonneg_left j z.1)

#print axioms source_four
#print axioms Carries.cap_le
#print axioms fixed

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
