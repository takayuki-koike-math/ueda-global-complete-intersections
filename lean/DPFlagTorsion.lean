import DPFlagRoots
import DPFlagGeneration
import SliceZero

/-! # §5. The torsion case for the flag of strict transforms -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {L : HolBundle.Object AX 1} {i : A.object ⟶ AX.object}
    {r d : ℕ} {s : Fin r → sec L.sheaf ⊤}

/-- The section lifted from the curve and the powers of the original
    defining sections together generate the sheaf at every point. -/
theorem generators (hz : NoOtherZeros i s) (t : sec (Line.power L d).sheaf ⊤)
    (ht : ∀ p : Y, ev (Line.power L d) t (i.val.base p) ≠ 0) :
    ∃ v : Fin r → sec (Line.power L d).sheaf ⊤, (∀ j, IsPower (s j) d (v j)) ∧
      Coherence.Spans (Line.power L d).sheaf (Fin.cons t v) := by
  choose v hv using fun j => power_section (s j) d
  refine ⟨v,hv,spans (L := Line.power L d) (Fin.cons t v) ?_⟩
  intro x
  by_cases hx : x ∈ Set.range i.val.base
  · obtain ⟨p,rfl⟩ := hx
    refine ⟨0,?_⟩
    rw [Fin.cons_zero]
    exact ht p
  obtain ⟨W,hw,⟨e⟩⟩ := slice_frame L.rank x
  have hn : ∃ j, ev L (s j) x ≠ 0 := by
    by_contra! h
    apply hx
    apply hz x W e hw
    funext j
    exact not_ne_iff.mp (mt (ev_ne (s j) e hw).mpr (not_ne_iff.mpr (h j)))
  obtain ⟨j,hj⟩ := hn
  refine ⟨j.succ,?_⟩
  rw [Fin.cons_succ]
  exact (hv j).nonzero hj

theorem vanish_on_curve {m : ℕ} {bx : AX.Pure (m+r)} (tr : IsTransverse i bx s) :
    ∀ p : Y, ∀ j, ev L (s j) (i.val.base p) = 0 := by
  intro p j
  obtain ⟨W,e,hw,hz,_⟩ := tr p
  rw [ev_eq (s j) e hw]
  change components s e (i.val.base p) j • _ = _
  rw [hz,Pi.zero_apply,zero_smul]

namespace Flag

variable {n ℓ : ℕ} (F : Flag n)

abbrev curve := F.inclusion n le_rfl

theorem torsion_sections (hℓ : 0 < ℓ) (b : F.Boundary ℓ)
    (ht : ℓ • Line.cl (F.level 0).L = 0)
    {s : Fin r → sec (F.level n).L.sheaf ⊤} (hz : NoOtherZeros F.curve s) :
    ∃ (t : (F.level n).Global ℓ) (v : Fin r → (F.level n).Global ℓ),
      (∀ p : (F.level 0).X, ev (Line.power (F.level n).L ℓ) t (F.curve.val.base p) ≠ 0) ∧
      (∀ j, IsPower (s j) ℓ (v j)) ∧
      Coherence.Spans ((F.level n).M ℓ) (Fin.cons t v) := by
  have he : Isomorphic (Line.power (F.level 0).L ℓ) (Line.trivial (F.level 0).A) :=
    (Line.eq_iff _ _).mp (by rw [Line.power_class,ht,Line.zero])
  obtain ⟨t,hn⟩ := F.section_ne hℓ b he
  obtain ⟨v,hv,hg⟩ := generators (L := (F.level n).L) hz t hn
  exact ⟨t,v,hn,hv,hg⟩

/-- Applied to the flag, this uses only the two boundary vanishings,
    the torsion relation and the zero locus of the defining sections. -/
theorem torsion (hℓ : 0 < ℓ) (b : F.Boundary ℓ)
    (ht : ℓ • Line.cl (F.level 0).L = 0)
    {s : Fin r → sec (F.level n).L.sheaf ⊤} (hz : NoOtherZeros F.curve s)
    (hy : ∀ p : (F.level 0).X, ∀ j, ev (F.level n).L (s j) (F.curve.val.base p) = 0) :
    Cartan.GlobalGeneration ((F.level n).M ℓ) ∧ RootFrames F.curve (F.level n).L ℓ ∧
      FlatNear F.curve (F.level n).L.sheaf ∧ InfiniteType F.curve s := by
  obtain ⟨t,v,hn,_,hg⟩ := F.torsion_sections hℓ b ht hz
  have hr := roots (i := F.curve) (L := (F.level n).L) hℓ t hn
  exact ⟨generated (L := Line.power (F.level n).L ℓ) (Fin.cons t v) hg,hr,
    hr.flat hℓ,infinite (L := (F.level n).L) (hr.flat hℓ) s hy⟩

end Flag

end
end KT3.CI.DP

#print axioms KT3.CI.DP.generators
#print axioms KT3.CI.DP.vanish_on_curve
#print axioms KT3.CI.DP.Flag.torsion_sections
#print axioms KT3.CI.DP.Flag.torsion
