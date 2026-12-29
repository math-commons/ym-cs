import WilsonSpacePlaceRigid
/-!
# Every off-diagonal entry is insensitive to null midpoint displacements
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked

open scoped ENNReal
variable {s t θ : ℝ} {p q S : ℕ} {v : ℤ → ℝ}

open Time
variable {N : ℕ → Shape} {b : ℕ → ℝ} {C : ∀ i, ℕ → Spatial (N i)}
    {k : ℕ} {W : ℕ → ℕ → ℝ → ℂ} (r : MatrixLimit N b k C θ W)

variable {x y : ℕ → ℤ} {a : ℕ}


def sep (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ)
    (C : ∀ i, ℕ → Spatial (N i)) (p q i : ℕ) (v : ℤ) :=
  (mix N b k C p p i v).re + (mix N b k C q q i v).re -
    2 * (mix N b k C p q i v).re

include r

theorem replacement (h : delta W p q (1/2) = 0) (a : ℕ)
    (d : t ∈ Set.Ioo (0:ℝ) 1) : W p a t = W q a t ∧ W a p t = W a q t := by
  obtain ⟨E,i,j,l,φ,u⟩ := hilbert r.pos r.cont
  have e : packet φ p t = packet φ q t :=
    u.midpoint_equal ((u.midpoint_iff p q).mp h) (position_zone d)
  have z (l m : ℕ) : ⟪packet φ l t,packet φ m t⟫_ℂ = W m l t - 1 := by
    simpa only [show (t+t)/2=t by ring] using u.packet_pair (p:=l) (q:=m) d d
  constructor
  · rw [← sub_left_inj (a:=(1:ℂ)),← z,← z,e]
  rw [← sub_left_inj (a:=(1:ℂ)),← z,← z,e]

theorem sep_limit (p q : ℕ) (d : t ∈ Set.Ioo (0:ℝ) 1) (v : Near (span N) atTop x t) :
    Tendsto (fun i => sep N b k C p q i (x i)) atTop (𝓝 (delta W p q t)) := by
  have l (i j : ℕ) := Complex.continuous_re.continuousAt.tendsto.comp (r.samples i j t d x v)
  exact ((l p p).add (l q q)).sub ((l p q).const_mul 2)

#print axioms replacement
#print axioms sep_limit
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
