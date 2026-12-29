import Successive

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Occurrence CountableRows Vertices MeasureTheory Evaluation
noncomputable section
open Ward Ward.Path Ward.Link Torus OutputRow

open Filter
open scoped Topology
variable {H M : Shape} {ρ : ℝ}

/-- The real comparison domain can be strictly smaller than the
analytic polydisk, with no path of small intermediate gauge frames. -/
structure Domain (H : Shape) where
  carrier : Set (Field H)
  near : carrier ∈ 𝓝 1

abbrev RealAngles (H : Shape) := Letter H → ℝ

def Related (D : Domain H) (ρ : ℝ) (u w : RealAngles H) :=
  Scalar.fitsUnit u ∧ Scalar.fitsUnit w ∧
    ∃ (g : Frames H) (V : Field H), V ∈ D.carrier ∧ rotate g V ∈ D.carrier ∧
      u = angular ρ (rotate g V) ∧ w = angular ρ V

def Invariant (D : Domain H) (ρ : ℝ) (x : Family H) :=
  ∀ u w, Related D ρ u w → ∀ y, Scalar.value (x y) u = Scalar.value (x y) w

variable {D : Domain H} {B : Domain M}

theorem local_pairs (D : Domain H) (ρ : ℝ) (c : SU) :
    ∀ᶠ p : Frames H × Field H in 𝓝 ((fun _ => c),1),
      Related D ρ (angular ρ (rotate p.1 p.2)) (angular ρ p.2) := by
  have h : Continuous (fun p : Frames H × Field H => rotate p.1 p.2) := by
    unfold rotate
    fun_prop
  have t := h.tendsto ((fun _ => c),1)
  have r : rotate (N := H) (fun _ => c) 1 = 1 := by ext; simp [rotate]
  rw [r] at t
  have q : Tendsto (@Prod.snd (Frames H) (Field H)) (𝓝 ((fun _ => c),1)) (𝓝 1) :=
    continuous_snd.tendsto _
  filter_upwards [sides ρ c,t D.near,q D.near] with p hp ht hq
  exact ⟨hp.1,hp.2,p.1,p.2,hq,ht,rfl,rfl⟩

theorem Invariant.germ {x : Family H} (a : Invariant D ρ x) (y) : Gauge (x y) ρ := by
  intro c
  filter_upwards [local_pairs D ρ c] with p h
  exact a _ _ h y

def Tracks (D : Domain H) (B : Domain M) (ρ : ℝ) (P : Map H M) :=
  ∀ u w, Related B ρ u w → ∃ v z, Related D ρ v z ∧
    (∀ j, Scalar.value (P.rows j) u = (v j:ℂ)) ∧
    (∀ j, Scalar.value (P.rows j) w = (z j:ℂ))

open Scalar

theorem follow (P : Map H M) (F : Series (Letter H))
    {u : RealAngles M} {v : RealAngles H} (hu : fitsUnit u) (hv : fitsUnit v)
    (e : ∀ j, value (P.rows j) u = (v j:ℂ)) : value (subst F P.rows) u = value F v := by
  let χ := realTest u hu
  let z := realTest v hv
  have r (i) : evaluate χ (P.rows i) = z.atM (Finsupp.single i 1) := by
    change evaluate (realTest u hu) _ = (realTest v hv).atM _
    rw [read,e,realTest,point]
  have a := (test χ).hasSum (exists_action P.rows P.bound F).1.hasSum
  have b := (test z).hasSum (AbsoluteSeries.reconstruct F)
  rw [← read u _ hu,← read v _ hv]
  exact a.unique (b.congr_fun fun m => reads F P.rows χ z r m)

end
end YMCS.AnalyticHistory
