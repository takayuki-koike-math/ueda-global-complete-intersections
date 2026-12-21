import JetIdealPower
import JetVectorChartsData
import Lemma24Extension

/-! # Finite type and compatibility in powers of the transverse ideal -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.VectorJet
noncomputable section
open KT3.JetEquations
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι] [Nonempty ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}


def InPower (A : Atlas Y) (p : Y) (g : Y × (ι → ℂ) → (ι → ℂ)) (d : ℕ) : Prop :=
  ∀ l, ∃ h : AnalyticAt ℂ (fun q : ComplexTangent.H (A.chart p).dim × (ι → ℂ) =>
      g ((A.chart p).e.symm q.1,q.2) l) ((A.chart p).e p,0),
    Jet.germ h ∈ Jet.normalIdeal ((A.chart p).e p) ι ^ d

omit [Nonempty ι] in
theorem power_iff {g : Y × (ι → ℂ) → (ι → ℂ)}
    (hg : Regular A (fun y z => g (y,z)) p) (d : ℕ) :
    InPower A p g d ↔ g =O[𝓝 (p,0)] (fun q => ‖q.2‖ ^ d) := by
  let c := (A.chart p).e
  have ht : Tendsto (fun q : Y × (ι → ℂ) => (c q.1,q.2)) (𝓝 (p,0)) (𝓝 (c p,0)) :=
    ((c.continuousAt (A.mem p)).tendsto.comp continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto
  have hr : Tendsto (fun q : ComplexTangent.H (A.chart p).dim × (ι → ℂ) =>
      (c.symm q.1,q.2)) (𝓝 (c p,0)) (𝓝 (p,0)) :=
    ((c.tendsto_symm (A.mem p)).comp continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto
  constructor
  · intro h
    apply isBigO_pi.mpr
    intro l
    obtain ⟨ha,he⟩ := h l
    refine (((Jet.normal_ideal_iff ha d).mp he).comp_tendsto ht).congr' ?_ EventuallyEq.rfl
    filter_upwards [continuousAt_fst.eventually (c.open_source.eventually_mem (A.mem p))] with q hq
    change g (c.symm (c q.1),q.2) l = g q l
    rw [c.left_inv hq]
  · intro h l
    have hA : AnalyticAt ℂ (localMap A p (fun y z => g (y,z))) (c p,0) := hg
    have ha := (analyticAt_pi_iff (f := fun l q =>
      localMap A p (fun y z => g (y,z)) q l)).mp hA l
    exact ⟨ha,(Jet.normal_ideal_iff ha d).mpr ((isBigO_pi.mp h l).comp_tendsto hr)⟩

variable {B : Coordinates N ι} {u : System J ι Y}

structure IdealType (A : Atlas Y) (B : Coordinates N ι) (m : ℕ) (u : System J ι Y) : Prop where
  tangent : ∀ j, Tangent A (U j) (u j)
  glue : ∀ j k p, p ∈ U j → p ∈ U k → InPower A p (defect B u j k p) (m+2)

def IdealInfinite (A : Atlas Y) (B : Coordinates N ι) : Prop :=
  ∀ m, ∃ u, IdealType A B m u

omit [Nonempty ι] in
theorem ideal_type_iff (hB : HolChanges A B) : IdealType A B m u ↔ OfType A B m u := by
  constructor
  · intro h
    refine ⟨h.tangent, fun j k p hj hk => ?_⟩
    exact (power_iff (defect_regular hB h.tangent hj hk) _).mp (h.glue j k p hj hk)
  · intro h
    refine ⟨h.tangent, fun j k p hj hk => ?_⟩
    exact (power_iff (defect_regular hB h.tangent hj hk) _).mpr (h.glue j k p hj hk)

omit [Nonempty ι] in
theorem ideal_infinite_iff (hB : HolChanges A B) : IdealInfinite A B ↔ Infinite A B :=
  forall_congr' fun _ => exists_congr fun _ => ideal_type_iff hB

def IdealStages (A : Atlas Y) (B : Coordinates N ι) (F : Coefficients U ι) : Prop :=
  ∀ m, ∃ u, OpenStage A B F m u ∧ IdealType A B m u ∧
    ∀ d, m ≤ d → ∀ v, IdealType A B d v → ∀ j p, p ∈ U j →
      InPower A p (fun q => u j q.1 q.2 - v j q.1 q.2) (m+2)

omit [Nonempty ι] in
theorem Compatible.ideal {F : Coefficients U ι} (hB : HolChanges A B) (h : Compatible A B F) :
    IdealStages A B F := by
  intro m
  obtain ⟨u,hu,he⟩ := h m
  refine ⟨u,hu,(ideal_type_iff hB).mpr hu.1,?_⟩
  intro d le v hv j p hp
  have reg : Regular A (fun y z => u j y z - v j y z) p :=
    AnalyticAt.sub (hu.1.tangent j p hp).1 (hv.tangent j p hp).1
  exact (power_iff reg _).mpr (he d le v ((ideal_type_iff hB).mp hv) j p hp)

end
end KT3.VectorJet
#print axioms KT3.VectorJet.power_iff
#print axioms KT3.VectorJet.ideal_type_iff
#print axioms KT3.VectorJet.ideal_infinite_iff
#print axioms KT3.VectorJet.Compatible.ideal
