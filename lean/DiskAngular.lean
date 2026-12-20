import DiskTube
import AngularInterval
import NormalJacobian

/-! # The angular fibre of an actual normal disk tube

A frame is a pointwise length-preserving identification of each normal
fibre with the complex plane. No continuity in the base variable is assumed.
All assertions about continuity below are local. -/
namespace ANNS.NormalTube
open Bundle NormalGeometry Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold
open KT3.SerreTube.Face
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 65536

variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y M : Type} [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : NativeMetric E M} {i : Y → M}

structure AngularFrame (g : NativeMetric E M) (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [ChartedSpace F Y] (i : Y → M) where
  e : (Y × ℂ) ≃ normalSet g F i
  base : ∀ p, (e p).val.1 = p.1
  length : ∀ p, normalLength g (e p) = ‖p.2‖

namespace AngularFrame
variable (V : AngularFrame g F i)

def point (t : ℝ) (p : Y × ℝ) := V.e (p.1,t • KT3.Normal.dir p.2)

theorem norm {t : ℝ} (ht : 0 ≤ t) (p : Y × ℝ) :
    normalLength g (V.point t p) = t :=
  (V.length _).trans (KT3.Normal.angular_norm ht p.2)

theorem cont {p : Y × ℝ} {t : ℝ} (h : ContinuousAt V.e (p.1,t • KT3.Normal.dir p.2)) :
    ContinuousAt (V.point t) p :=
  h.comp (f := fun q : Y × ℝ => (q.1,t • KT3.Normal.dir q.2))
    (continuous_fst.prodMk ((continuous_const (y := t)).smul
      (KT3.Normal.continuous_dir.comp continuous_snd))).continuousAt

variable [FiniteDimensional ℝ E] [T2Space M]
    (T : DiskTube g F i) {t : ℝ}

def circle (t : ℝ) (p : Y × ℝ) := onNormal g F i (V.point t p)

omit [T2Space M] in
theorem in_tube (ht : 0 ≤ t) (hr : t ≤ T.bound) (p : Y × ℝ) :
    V.point t p ∈ T.N.source := T.sub ((V.norm ht p).trans_le hr)

theorem radius (ht : 0 ≤ t) (hr : t ≤ T.bound) (p : Y × ℝ) :
    T.radius (V.circle t p) = t :=
  (T.radius_on (v := V.point t p) ((V.norm ht p).trans_le hr)).trans (V.norm ht p)

theorem continuousAt (ht : 0 ≤ t) (hr : t ≤ T.bound) {p : Y × ℝ}
    (h : ContinuousAt V.e (p.1,t • KT3.Normal.dir p.2)) :
    ContinuousAt (V.circle t) p :=
  ((T.N.toChart T.z).continuousAt (V.in_tube T ht hr p)).comp (V.cont h)

theorem injective (ht : 0 < t) (hr : t ≤ T.bound) :
    InjOn (V.circle t) (univ ×ˢ Ico (0:ℝ) (2 * Real.pi)) := by
  intro p hp q hq he
  have hh := (T.N.toChart T.z).injOn (V.in_tube T ht.le hr p) (V.in_tube T ht.le hr q) he
  have hv : (p.1,t • KT3.Normal.dir p.2) = (q.1,t • KT3.Normal.dir q.2) := V.e.injective hh
  have h₁ := congrArg Prod.fst hv
  have h₂ := congrArg Prod.snd hv
  exact Prod.ext h₁ (KT3.Normal.angular_inj ht hp.2 hq.2 h₂)

theorem onto (hr : t < T.bound) {x : M} (hx : T.radius x = t) :
    ∃ p ∈ univ ×ˢ Ico (0:ℝ) (2 * Real.pi), V.circle t p = x := by
  obtain ⟨v,hv,he⟩ := (show x ∈ onNormal g F i '' normalDisk g F i t from
    T.closed_disk hr ▸ (show x ∈ {y | T.radius y ≤ t} from hx.le))
  have hv' : v ∈ normalDisk g F i T.bound := (show normalLength g v ≤ t from hv).trans hr.le
  let p := V.e.symm v
  have hp : V.e p = v := V.e.apply_symm_apply v
  have ht : ‖p.2‖ = t := by
    rw [← V.length p,hp,← T.radius_on hv',he,hx]
  obtain ⟨l,hl,hz⟩ := KT3.Normal.dir_Ico_onto (z := p.2)
  rw [ht] at hz
  refine ⟨(p.1,l),⟨trivial,hl⟩,?_⟩
  change onNormal g F i (V.e (p.1,t • KT3.Normal.dir l)) = x
  rw [hz,Prod.mk.eta,hp,he]

end AngularFrame
end
end ANNS.NormalTube

#print axioms ANNS.NormalTube.AngularFrame.radius
#print axioms ANNS.NormalTube.AngularFrame.continuousAt
#print axioms ANNS.NormalTube.AngularFrame.injective
#print axioms ANNS.NormalTube.AngularFrame.onto
