import WilsonSpaceWitness
import Mathlib.MeasureTheory.Function.L2Space
/-!
# A time-symmetric normalization of the two thermal slots
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

open scoped ENNReal
variable {s t θ : ℝ} {p q : ℕ}


def position (t : ℝ) : ℂ := (((t-1/2)/2:ℝ):ℂ)

def packet (φ : Point → E) (p : ℕ) (t : ℝ) : E :=
  state φ p (position t)

def clock : Measure ℝ := volume.restrict (Set.Ioo (0:ℝ) 1)

instance : IsFiniteMeasure clock := by
  unfold clock
  infer_instance

lemma position_zone (h : t ∈ Set.Ioo (0:ℝ) 1) : position t ∈ zone :=
  half_lag (t:=t-1/2) ⟨by linarith [h.1],by linarith [h.2]⟩

include u

theorem Represents.packet_cont (p : ℕ) :
    ContinuousOn (packet φ p) (Set.Ioo (0:ℝ) 1) := by
  intro t h
  exact ((u.continuous_state p (position_zone h)).comp (f:=position)
    (show ContinuousAt position t by unfold position; fun_prop)).continuousWithinAt

theorem Represents.packet_pair (a : s ∈ Set.Ioo (0:ℝ) 1) (b : t ∈ Set.Ioo (0:ℝ) 1) :
    ⟪packet φ p s,packet φ q t⟫_ℂ = W q p ((s+t)/2) - 1 := by
  rw [packet,packet,u.entry (position_zone a) (position_zone b),position,position,
    Complex.conj_ofReal,← Complex.ofReal_add,
    kernel_on_real g c _ _ (show (t-1/2)/2 + (s-1/2)/2 ∈ interval from
      ⟨by linarith [a.1,b.1],by linarith [a.2,b.2]⟩)]
  rw [show 1/2+((t-1/2)/2+(s-1/2)/2) = (s+t)/2 by ring]

theorem Represents.packet_square (a : t ∈ Set.Ioo (0:ℝ) 1) :
    ‖packet φ p t‖ ^ 2 = (W p p t).re - 1 := by
  have v := congrArg Complex.re (u.packet_pair (p:=p) (q:=p) a a)
  rw [show (t+t)/2=t by ring,Complex.sub_re,Complex.one_re,← RCLike.re_to_complex,
    inner_self_eq_norm_sq] at v
  exact v

#print axioms position_zone
#print axioms Represents.packet_cont
#print axioms Represents.packet_pair
#print axioms Represents.packet_square
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
