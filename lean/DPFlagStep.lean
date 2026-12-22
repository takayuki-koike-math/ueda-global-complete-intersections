import DPFlagExact

/-! # §5. Constructing the flag sequences from the geometric divisors -/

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

open AnalyticGeometry AnalyticGeometry.Cartier.Pullback KT3.IdealSequence CLPT

namespace Divisor

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {L : HolBundle.Object AX 1} {N : HolBundle.Object A 1}

/-- Tensoring the ideal by the (a+1)-st power gives the a-th power. -/
def timesIso (hI : Modules.Invertible (sheaf i))
    (hL : Line.cl L = -lineClass (sheaf i) hI) (a : ℕ) :
    (Line.power L a).sheaf ≅ K (Line.power L (a+1)).sheaf (sheaf i) := by
  apply Classical.choice
  apply (class_eq_iff (Line.power L a).rank
    (Framing.invertible_tensor (Line.power L (a+1)).rank hI)).mp
  refine Eq.trans ?_ (Framing.remark_3_104_tensor (Line.power L (a+1)).rank hI).symm
  change Line.cl (Line.power L a) = Line.cl (Line.power L (a+1)) +
    (show Pic (InternalHom.space AX.functions) from lineClass (sheaf i) hI)
  rw [Line.power_class,Line.power_class,succ_nsmul,add_assoc,hL,neg_add_cancel,add_zero]

/-- A single restriction identity in the Picard group identifies all powers. -/
def traceIso (hr : Intersection.restrictLine i (Line.cl L) = Line.cl N) (a : ℕ) :
    image i (Line.power L a).sheaf ≅ ImageComparison.direct i (Line.power N a).sheaf := by
  apply (Modules.direct i.val.toShHom).mapIso
  apply Classical.choice
  apply (class_eq_iff (FramePullback.invertible (ringed i) (Line.power L a).rank)
    (Line.power N a).rank).mp
  refine (Intersection.restrict_apply i (Line.power L a).rank).symm.trans ?_
  change Intersection.restrictLine i (Line.cl (Line.power L a)) = Line.cl (Line.power N a)
  rw [Line.power_class,Line.power_class,map_nsmul,hr]

end Divisor

/-- A geometric step of the flag. A section of the ambient line cuts
    out the preceding stage transversely and there are no other zeros. -/
structure Cut (S T : Stage) (d : ℕ) where
  i : S.A.object ⟶ T.A.object
  closed : ClosedEmbedding.Presentation i
  t2 : T2Space T.X
  countable : SecondCountableTopology T.X
  small : S.A.Pure d
  large : T.A.Pure (d+1)
  definingSection : sec T.L.sheaf ⊤
  simple : IsTransverse i large (fun _ : Fin 1 => definingSection)
  zeros : NoOtherZeros i (fun _ : Fin 1 => definingSection)
  line : Intersection.restrictLine i (Line.cl T.L) = Line.cl S.L

namespace Cut

variable {S T : Stage} {d : ℕ} (C : Cut S T d)

/-- The divisor sequence follows from the cut, including the ideal
    and restriction maps. No cohomology input enters this construction. -/
def step : Step S T := by
  let := C.t2
  let := C.countable
  have hI := rank_one C.closed C.large C.small
  have hL : Line.cl T.L = -lineClass (sheaf C.i) hI :=
    ideal_class C.closed C.small T.L.rank C.simple C.zeros
  let e := Divisor.timesIso hI hL
  let u := Divisor.traceIso C.line
  exact {
    i := C.i
    closed := C.closed
    mult := fun a => (e a).hom ≫ base hI.finite (T.M (a+1))
    restrict := fun a => Divisor.restrict C.i (T.M (a+1)) ≫ (u (a+1)).hom
    zero := fun a => Divisor.zero hI (Line.power T.L (a+1)).rank (e a) (u (a+1))
    seq := fun a => Divisor.short C.closed hI (Line.power T.L (a+1)).rank (e a) (u (a+1)) }

theorem step_inclusion : C.step.i = C.i := rfl

end Cut

/-- The flag used in the cohomology induction, from successive cuts alone. -/
def Flag.ofCuts {n : ℕ} (stages : ℕ → Stage)
    (cuts : ∀ k, k < n → Cut (stages k) (stages (k+1)) (k+1)) : Flag n :=
  ⟨stages,fun k hk => (cuts k hk).step⟩

end
end KT3.CI.DP

#print axioms KT3.CI.DP.Divisor.timesIso
#print axioms KT3.CI.DP.Divisor.traceIso
#print axioms KT3.CI.DP.Cut.step
#print axioms KT3.CI.DP.Cut.step_inclusion
#print axioms KT3.CI.DP.Flag.ofCuts
