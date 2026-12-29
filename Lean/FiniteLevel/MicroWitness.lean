import MicroDifference
/-!
# Inward real samples at every complex scale and every coupling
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
open Mirror.Perturb
namespace Micro
variable {z : ℂ} {f : ℂ → ℂ} {R t : ℝ}

def space := (atTop : Filter ℕ) ×ˢ 𝓟 (Set.Icc (1:ℝ) 2)

def field (l n m : ℕ) (a : ℕ × ℝ) := change l n m a.1 a.2
def scaleAt (c : ℝ) (n m : ℕ) (a : ℕ × ℝ) := reach c n m a.1

lemma inward (h : x ∈ Set.Icc (1:ℝ) 2) (u : 0 ≤ t) (b : t ≤ 1/2) :
    ∃ s : ℝ, |s| = 1 ∧ x - t * s ∈ Set.Icc (1:ℝ) 2 := by
  rcases le_total x (3/2) with a|a
  · exact ⟨-1,by norm_num,by linarith [h.1],by linarith⟩
  exact ⟨1,by norm_num,by linarith,by linarith [h.2]⟩

lemma sample_in (c : ℝ) (l n m : ℕ) (v : 0 < t) (b : 0 < δ) :
    ∀ᶠ a in space, ∃ z : ℂ, ‖z‖ = t ∧
      ‖field l n m a ((scaleAt c n m a:ℂ)*z)‖ < δ := by
  let r := unit c * t
  have p : 0 < r := mul_pos (unit_pos _) v
  have y : Tendsto (fun j => r / size n m j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (size_top n m)
  refine eventually_prod_principal_iff.mpr ?_
  filter_upwards [oscillation l n m r b,y.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/2)] with j q g x h
  have e := div_pos p (size_pos n m j)
  obtain ⟨s,u,w⟩ := inward h e.le g.le
  let z := x - r/size n m j * s
  have d : |z-x| = r/size n m j := by
    rw [abs_sub_comm,show x-z = r/size n m j * s by unfold z; ring,
      abs_mul,u,mul_one,abs_of_pos e]
  refine ⟨↑(t*s),?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,u,abs_of_pos v,mul_one]
  change ‖change l n m j x ((reach c n m j:ℂ) * ↑(t*s))‖ < δ
  have f : reach c n m j * (t*s) = base j * (x-z) := by unfold z r reach; ring
  rw [← Complex.ofReal_mul,f,change_eq l n m j h w,Complex.norm_real,Real.norm_eq_abs]
  exact q _ h _ w d.le

theorem vanishing (l n m : ℕ) (p : Prices 1 D) :
    Vanishing space (field l n m) (scaleAt (Mirror.fee l D) n m) := by
  refine ⟨eventually_prod_principal_iff.mpr ?_,fun _ e _ _ b => sample_in _ _ _ _ e b⟩
  filter_upwards [sizing n m 1,sizing n m 2] with j u v x h
  exact controlled u v p h l

#print axioms inward
#print axioms sample_in
#print axioms vanishing

end Micro

end YMCS.Marked.FiniteLevel.Flow
