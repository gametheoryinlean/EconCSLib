/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.GameTheory.ExtensiveGame.Observed.Morphism.Structural

/-!
# EconCSLib.GameTheory.ExtensiveGame.Observed.Morphism.Inverse

Inverse strict observed-EFG isomorphisms via controlled structural inversion.
-/

@[expose] public section

namespace ExtensiveGame.ObservedGame

universe uV

variable {N U : Type*}

namespace Iso

variable {G H : ObservedGame N U}

/-- The inverse dependent information-action equivalence at a target
information state. -/
def inverseInfoActionEquiv (e : G.Iso H) (i : N)
    (targetInformation : H.InfoState i) :
    H.InfoAction i targetInformation ≃
      G.InfoAction i ((e.infoStateEquiv i).symm targetInformation) :=
  e.toControlledIso.inverseInfoActionEquiv i targetInformation

/-- Reverse the decision-information square at the image of a source
history. -/
theorem inverseInfoAt (e : G.Iso H)
    (history : G.base.toArena.HistoryFrom G.base.init)
    (i : N)
    (hsource : G.base.mover history.1 = some i)
    (hsource_nonterminal : G.base.toArena.IsDecision history.1)
    (htarget :
      H.base.mover (e.historyIso.stateEquiv history).1 = some i)
    (htarget_nonterminal :
      H.base.toArena.IsDecision
        (e.historyIso.stateEquiv history).1) :
    (e.infoStateEquiv i).symm
        (H.infoAt
          (e.historyIso.stateEquiv history) i htarget
          htarget_nonterminal) =
      G.infoAt history i hsource hsource_nonterminal :=
  e.toControlledIso.inverseInfoAt history i hsource hsource_nonterminal
    htarget htarget_nonterminal

/-- Reverse a strict structural isomorphism of observed EFGs. -/
def symm (e : G.Iso H) : H.Iso G :=
  ofControlledIso e.toControlledIso.symm fun history hterminal => by
    have hsourceTerminal :
        G.base.isTerminal (e.historyIso.stateEquiv.symm history).1 := by
      apply (e.historyIso.isTerminal_iff (e.historyIso.stateEquiv.symm history)).mpr
      simpa using! hterminal
    simpa using!
      (e.map_payoff (e.historyIso.stateEquiv.symm history) hsourceTerminal).symm

end Iso

end ExtensiveGame.ObservedGame
