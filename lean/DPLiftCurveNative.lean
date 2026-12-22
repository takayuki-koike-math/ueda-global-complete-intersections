import DPLiftCurvePoint
import ANNS.ChapterIII.KodairaOpenSections

/-! # §2.2. Detecting a simple point divisor in a holomorphic bundle frame -/

open TopologicalSpace Filter Set CategoryTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section

open AnalyticGeometry CurveIndex Cartier Cartier.Twist Principal
open Descent Descent.Frame HolBundle KodairaEmbedding

variable {Y : TopCat.{0}} {A : Atlas Y} {q : Y} {T : Opens Y}

def sheafFrame (L : HolBundle.Object A 1) (j : L.data.I) :
    Descent.Frame L.sheaf (L.data.U j) :=
  (RankDescent.Triv.reindex (L.data.localFrame j).basisChart.chart
    (Equiv.refl (Fin 1))).lineFrame

theorem frame_value (L : HolBundle.Object A 1) (j : L.data.I)
    (s : ∀ y, L.V y) (hs : ∀ y, L.data.Good s y)
    {y : Y} (hy : y ∈ L.data.U j) :
    components (fun _ : Fin 1 => ofGood L s hs) (sheafFrame L j) y =
      L.data.read j y (s y) := by
  funext l
  rw [Subsingleton.elim l 0]
  let z : L.data.U j := ⟨y,hy⟩
  have h : components (fun _ : Fin 1 => ofGood L s hs) (sheafFrame L j) y 0 =
      inFrame L (L.data.localFrame j) (ofGood L s hs) y := by
    refine (components_val (fun _ : Fin 1 => ofGood L s hs) (sheafFrame L j) le_rfl z 0).trans ?_
    exact (Atlas.value (readSection L (L.data.localFrame j) le_rfl
      (resM le_top (ofGood L s hs)) 0) z).trans
        (read_point L (L.data.localFrame j) (ofGood L s hs) z)
  rw [h,inFrame,sectionAt_ofGood,L.data.read_localFrame (i := j) hy]

variable [T2Space Y] [SecondCountableTopology Y]

theorem point_of_native (b : A.Pure 1) (L : HolBundle.Object A 1)
    (s : ∀ y, L.V y) (hs : ∀ y, L.data.Good s y)
    (hz : ∀ y, s y = 0 ↔ y = q) (j : L.data.I) (hj : q ∈ L.data.U j)
    (hd : Function.Surjective (fderiv ℂ ((fun y => L.data.read j y (s y)) ∘ (b.coord q).symm)
      (b.coord q q))) :
    Line.cl L = pic (pointDivisor A.manifold (A.pure_iff.mpr b) q) := by
  let t := fun _ : Fin 1 => ofGood L s hs
  refine point_of_zero (q := q) b L.rank t ?_ (sheafFrame L j) hj ?_
  · intro U a y hy
    obtain ⟨k,hk⟩ := L.data.cover y
    have h : components t (sheafFrame L k) y = 0 ↔ y = q := by
      rw [show components t (sheafFrame L k) y = _ from frame_value L k s hs hk,← hz]
      exact ⟨fun e => by rw [← L.data.write_read (i := k) hk (s y),e,map_zero],
        fun e => by rw [e,map_zero]⟩
    constructor
    · intro e
      apply h.mp
      rw [components_change t (sheafFrame L k) a hk hy,e,smul_zero]
    intro e
    rw [components_change t a (sheafFrame L k) hy hk,h.mpr e,smul_zero]
  have he : components t (sheafFrame L j) ∘ (b.coord q).symm =ᶠ[𝓝 (b.coord q q)]
      (fun y => L.data.read j y (s y)) ∘ (b.coord q).symm := by
    filter_upwards [((b.coord q).tendsto_symm (b.mem q)).eventually
      ((L.data.U j).isOpen.eventually_mem hj)] with y hy
    exact frame_value L j s hs hy
  rwa [he.fderiv_eq]

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.frame_value
#print axioms KT3.CI.DP.Strict.point_of_native
