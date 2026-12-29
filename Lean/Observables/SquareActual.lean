import SquareTest
import CutActual
import InfiniteCloverDetection

/-!
# One positive physical square suffices for the infinite-volume theory
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open Strip.Cutoff YMCS.Marked
variable {α w : ℕ → ℝ} {g R x y c S : ℝ} {k : ℤ} {l r : ℕ} {P : Period → ℝ}
  {X : ℕ → ℝ} {T : Tower α w g k R x y}

theorem purity_scalar (h : Candidate 1 l P) (q : 0 < R)
    (d : 13/14 ≤ purity (box P R) 2 2) : ThermalBound.Scalar l 1 :=
  Padding.two_cubes_scalar one_pos (by positivity : 0 < 1024*R)
    (square_to_cubes one_pos h q one_pos d)

theorem raw_square (j : 0 < S) (q : 0 < R) (s : SquareTest 1 l S R) :
    ThermalBound.Scalar l 1 := by
  obtain ⟨P,h,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact purity_scalar h q (s.lower one_pos h q j)

theorem cut_square (j : 0 < S) (q : 0 < R) (s : PureShape l S R 2 2 (1/14)) :
    ThermalBound.Scalar l 1 := by
  obtain ⟨P,h,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have v : (0:ℝ) < 2 := by norm_num
  exact purity_scalar h q ((by norm_num : (13:ℝ)/14 ≤ 1-1/14).trans (s.lower h j q v v))

theorem panel_square (h : Candidate 1 l P) (a : Profile α w 1 l P)
    (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (q : 0 < R)
    (v : OnShape α w 1 l R 2 2 (1/14)) : ThermalBound.Scalar l 1 := by
  have d : (0:ℝ) < 2 := by norm_num
  exact purity_scalar h q ((by norm_num : (13:ℝ)/14 ≤ 1-1/14).trans
    (v.lower a j e q d d (unpriced one_pos h q)))

open InfiniteBox

def OneVacuum (l : ℕ) :=
  Constructed l ∧
  (∃ μ, 0 < μ ∧ ClusterBound l μ ∧ ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : CommonTime.Flow E} {φ : StateWord → E},
      Theory l A φ → CommonTime.Gap A μ ∧ UniqueVacuum A φ) ∧
  (Survives l ↔ ∃ x, Detected (boxVariance l x))

theorem one_vacuum (v : ThermalBound.Scalar l 1) : OneVacuum l := by
  obtain ⟨s,μ,p,b⟩ := scalar_gap v
  obtain ⟨_,_,V,n,i,c,B,ψ,t⟩ := s
  exact ⟨construct v,⟨μ,p,t.cluster_of_gap (b t) (t.unique v),fun {_} _ _ _ {_} {_} u =>
    ⟨b u,u.unique v⟩⟩,detected_covariance v⟩

theorem actual_square (l : ℕ) :
    ∃ α : ℕ → ℝ, (∀ i, 0 < α i) ∧ Tendsto α atTop (𝓝[>] 0) ∧
      (∀ R, Nonempty (Tower α (truePrice α 1 l) 1 l R 2 2)) ∧
      ∀ R : ℝ, 0 < R → OnShape α (truePrice α 1 l) 1 l R 2 2 (1/14) →
      ThermalBound.Scalar l 1 ∧ OneVacuum l ∧ Padding.Spectral l ∧ Padding.Clean l := by
  obtain ⟨P,α,h,_,j,e,a,t,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  refine ⟨α,j,e,fun R => t R 2 2,fun _ q v => ?_⟩
  have b := panel_square h a j e q v
  exact ⟨b,one_vacuum b,Padding.spectral b,Padding.clean b⟩

#print axioms purity_scalar
#print axioms raw_square
#print axioms cut_square
#print axioms panel_square
#print axioms one_vacuum
#print axioms actual_square

end YMCS.Five.Exterior.Slab.Integrated
