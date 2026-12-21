import JetVectorChartsData

/-! # Product charts over the zero section and their overlap germs -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {e : Y → X} {U V : Opens Y} {n m r : ℕ} {p : Y}


structure Patch (A : Atlas Y) (AX : Atlas X) (e : Y → X) (U : Opens Y) (n r : ℕ) where
  c : OpenPartialHomeomorph X (H (n+r))
  d : OpenPartialHomeomorph Y (H n)
  split : H (n+r) ≃L[ℂ] H n × (Fin r → ℂ)
  ambient : AX.Admits ⟨n+r,c⟩
  axis : A.Admits ⟨n,d⟩
  trace : ∀ p, p ∈ U → e p ∈ c.source ∧ p ∈ d.source ∧ split (c (e p)) = (d p,0)

namespace Patch
variable (P : Patch A AX e U n r) (Q : Patch A AX e V m r)


def toProd (x : X) : Y × H r :=
  (P.d.symm (P.split (P.c x)).1,(P.split (P.c x)).2)

def fromProd (q : Y × H r) : X :=
  P.c.symm (P.split.symm (P.d q.1,q.2))

theorem to_zero (hp : p ∈ U) : P.toProd (e p) = (p,0) := by
  obtain ⟨_,hy,he⟩ := P.trace p hp
  rw [toProd,he]
  exact Prod.ext (P.d.left_inv hy) rfl

theorem unsplit_zero (hp : p ∈ U) : P.split.symm (P.d p,0) = P.c (e p) := by
  rw [← (P.trace p hp).2.2,P.split.symm_apply_apply]

theorem from_zero (hp : p ∈ U) : P.fromProd (p,0) = e p := by
  change P.c.symm (P.split.symm (P.d p,0)) = e p
  rw [P.unsplit_zero hp,P.c.left_inv (P.trace p hp).1]

theorem split_tendsto (hp : p ∈ U) :
    Tendsto (fun x => P.split (P.c x)) (𝓝 (e p)) (𝓝 (P.d p,0)) := by
  rw [← (P.trace p hp).2.2]
  exact P.split.continuous.continuousAt.tendsto.comp (P.c.continuousAt (P.trace p hp).1).tendsto

theorem unsplit_tendsto (hp : p ∈ U) :
    Tendsto (fun q : Y × H r => P.split.symm (P.d q.1,q.2)) (𝓝 (p,0)) (𝓝 (P.c (e p))) := by
  rw [← P.unsplit_zero hp]
  exact P.split.symm.continuous.continuousAt.tendsto.comp
    (((P.d.continuousAt (P.trace p hp).2.1).tendsto.comp continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto)

theorem to_tendsto (hp : p ∈ U) : Tendsto P.toProd (𝓝 (e p)) (𝓝 (p,0)) :=
  ((P.d.tendsto_symm (P.trace p hp).2.1).comp
    (continuousAt_fst.tendsto.comp (P.split_tendsto hp))).prodMk_nhds
      (continuousAt_snd.tendsto.comp (P.split_tendsto hp))

theorem from_tendsto (hp : p ∈ U) : Tendsto P.fromProd (𝓝 (p,0)) (𝓝 (e p)) :=
  (P.c.tendsto_symm (P.trace p hp).1).comp (P.unsplit_tendsto hp)

theorem to_from (hp : p ∈ U) : ∀ᶠ q in 𝓝 (p,0), P.toProd (P.fromProd q) = q := by
  obtain ⟨hx,hy,-⟩ := P.trace p hp
  filter_upwards [(P.unsplit_tendsto hp).eventually
    (P.c.open_target.eventually_mem (P.c.map_source hx)),
    continuousAt_fst.eventually (P.d.open_source.eventually_mem hy)] with q hq hf
  simp only [toProd,fromProd,P.c.right_inv hq,P.split.apply_symm_apply,P.d.left_inv hf]

theorem from_to (hp : p ∈ U) : ∀ᶠ x in 𝓝 (e p), P.fromProd (P.toProd x) = x := by
  obtain ⟨hx,hy,-⟩ := P.trace p hp
  filter_upwards [(P.split_tendsto hp).eventually
    (continuousAt_fst.eventually (P.d.open_target.eventually_mem (P.d.map_source hy))),
    P.c.open_source.eventually_mem hx] with x he hf
  simp only [fromProd,toProd,P.d.right_inv he,Prod.mk.eta,P.split.symm_apply_apply,P.c.left_inv hf]

theorem in_chart (hp : p ∈ U) (hq : p ∈ V) :
    ∀ᶠ q in 𝓝 (p,0), (Q.toProd (P.fromProd q)).1 ∈ (A.chart p).e.source :=
  ((Q.to_tendsto hq).comp (P.from_tendsto hp)).eventually
    (continuousAt_fst.eventually ((A.chart p).e.open_source.eventually_mem (A.mem p)))

end Patch
end
end KT3.CI
#print axioms KT3.CI.Patch.to_zero
#print axioms KT3.CI.Patch.unsplit_zero
#print axioms KT3.CI.Patch.from_zero
#print axioms KT3.CI.Patch.split_tendsto
#print axioms KT3.CI.Patch.unsplit_tendsto
#print axioms KT3.CI.Patch.to_tendsto
#print axioms KT3.CI.Patch.from_tendsto
#print axioms KT3.CI.Patch.to_from
#print axioms KT3.CI.Patch.from_to
#print axioms KT3.CI.Patch.in_chart
