import WickGrowth

/-!
# One sufficiently wide fixed shape on a single pair of sufficiently large volumes suffices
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

open Space (axis)
open Multiples (profile merge)
open FourStrip (Rel)
open scoped NNReal
variable {e : Fin q ≃ T × Fin m}

variable [CompleteSpace V]
variable {B : ℕ → ℝ} {w₀ : ι → ℝ}

open FourStrip (stack)
variable {i₀ j₀ : Axis} {P₀ : Plan q}

variable {R₀ : V →L[ℂ] V →L[ℂ] V}

open Choice (Probability)
variable (h : Selected.Model l r d L φ R₀)
variable {Q₀ : Fin d → ℝ} {i : Fin d}

variable {X Y X₀ Y₀ : ℝ}

variable {R₁ : ℝ} {N₁ : ι → ℕ} {R₂ : ι → ℝ}
variable {κ : Type} {I : Filter κ} {d₁ : κ → ℝ}

theorem Maxwell.test [I.NeBot] (a : Maxwell I d₁ l n R₁) (p : ∀ᶠ j in I, 0 < d₁ j)
    (z : Tendsto d₁ I (𝓝 0)) (i : 0 < R₁) (o : Ready l E n ε)
    (c : Room (siteWord mixed 1) (2*n))
    (b : budget r Wick.coefficient (E n) ε Wick.coefficient (Wick.root R₁) <
      3*Wick.coefficient^4) : PassAll l r n (E n) ε := by
  have v := (((z.pow 6).mul_const (r*higher l (2*n) ε mixed 1)).const_mul
    (4*Wick.coefficient^3)).const_sub (3*Wick.coefficient^4)
  rw [zero_pow (by decide : 6 ≠ 0),zero_mul,mul_zero,sub_zero] at v
  obtain ⟨j,f,g,k⟩ := (p.and ((cluster_room i o.growth.pos p z).and
    ((a.cost r (E n) ε).eventually_lt v b))).exists
  exact ⟨mixed,d₁ j/2,R₁*d₁ j,R₁*d₁ j,Wick.coefficient,d₁ j^6,
    half_pos f,Wick.coefficient_pos.le,by positivity,g,c,k⟩

theorem screen (s : Scalar l r) :
    ∃ (N : ℕ) (R : ℝ) (E B : ℕ → ℝ), ∀ n ≥ N, ∀ v ≥ R, Ready l E n (B n) ∧
      ∀ {κ : Type} {I : Filter κ} [I.NeBot] {d : κ → ℝ},
        (∀ᶠ j in I, 0 < d j) → Tendsto d I (𝓝 0) → Maxwell I d l n v →
        PassAll l r n (E n) (B n) := by
  obtain ⟨E,B,f,g,w⟩ := ready s
  have y := Wick.coefficient_pos
  have t := combined_limit r f g (U:=(atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ))
    tendsto_fst tendsto_snd
  obtain ⟨a,h,b,k,c⟩ := eventually_prod_iff.mp
    (t.eventually (gt_mem_nhds (show 0 < 3*Wick.coefficient^4 by positivity)))
  have u : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n;omega) tendsto_id
  obtain ⟨N,F⟩ := eventually_atTop.mp (w.and (h.and
    (u.eventually (site_valid mixed one_pos).rooms)))
  obtain ⟨R,G⟩ := eventually_atTop.mp (k.and (eventually_gt_atTop 0))
  refine ⟨N,R,E,B,fun n e v q => ?_⟩
  obtain ⟨o,p,x⟩ := F n e
  obtain ⟨d,i⟩ := G v q
  exact ⟨o,fun h z a => a.test h z i o x (c p d)⟩

#print axioms Maxwell.test
#print axioms screen

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
