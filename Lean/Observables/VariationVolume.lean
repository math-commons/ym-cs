import VariationLine

/-!
# Quadratic propagation in relative volume on a three dimensional thermal box
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Variation
open Torus Torus.ShortTrace
open LimitRank
variable {r m n j d : ℕ} {A B D E z x y u t s L ε δ μ : ℝ}
variable {W : ℕ → ℝ} {F : Box} {S : Spectrum F}

def factor (L t x y : ℝ) := t*x*y/L^3

theorem volume (S : Spectrum F) (p : 0 < L) (q : L ≤ t) (a : L ≤ x) (b : L ≤ y)
    (h : Accuracy F z d ε (Set.Icc L (6*L)))
    (v : 16^3 * factor L t x y ^ 2 * ε ≤ 1) :
    CloseAt F z d (16^3 * factor L t x y ^ 2 * ε) t x y := by
  have i : L ∈ Set.Icc L (6*L) := ⟨le_rfl,by linarith⟩
  have c : 0 ≤ ε := (abs_nonneg _).trans (h L i L i L i)
  have e : 16^3 * factor L t x y ^ 2 * ε =
      charge L t * (charge L x * (charge L y * ε)) := by
    unfold factor charge
    ring
  rw [e] at v ⊢
  have u : charge L x * (charge L y * ε) ≤ 1 :=
    le_trans (le_mul_of_one_le_left (by unfold charge; positivity) (charge_ge p q)) v
  have r : charge L y * ε ≤ 1 :=
    le_trans (le_mul_of_one_le_left (by unfold charge; positivity) (charge_ge p a)) u
  refine extend S p q (p.trans_le a) (p.trans_le b) v ?_
  intro s f
  have o := p.trans_le f.1
  refine turn S.tr (p.trans_le a) (p.trans_le b) o
    (extend S p a (p.trans_le b) o u ?_)
  intro j w
  have k := p.trans_le w.1
  exact turn S.tr (p.trans_le b) o k
    (extend S p b o k r (fun i t => h i t s f j w))

def deviation (d : ℕ) (μ L V : ℝ) :=
  16^3 * V^2 * (pref d * exp (-μ*L))

theorem rate (S : Spectrum F) (g : Fast F z d (pref d) μ) :
    ∀ᶠ L : ℝ in atTop, ∀ t x y V : ℝ, L ≤ t → L ≤ x → L ≤ y →
      factor L t x y ≤ V → deviation d μ L V ≤ 1 →
      CloseAt F z d (deviation d μ L V) t x y := by
  filter_upwards [g 6,eventually_gt_atTop 0] with L h p t x y V a b c f v
  have i := p.trans_le a
  have j := p.trans_le b
  have k := p.trans_le c
  have e : deviation d μ L (factor L t x y) ≤ deviation d μ L V := by
    have z : 0 ≤ factor L t x y := by unfold factor; positivity
    have := pref_pos d
    unfold deviation
    gcongr
  exact le_trans (volume S p a b c h (e.trans v)) e

#print axioms volume
#print axioms rate

end YMCS.Five.Exterior.Variation
