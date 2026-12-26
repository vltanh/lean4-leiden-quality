module

public meta import Lean.Elab.Command
import all LeidenQuality
import all LeidenQuality.Aggregate
import all LeidenQuality.Base
import all LeidenQuality.Binary
import all LeidenQuality.CPM
import all LeidenQuality.Cells
import all LeidenQuality.Cuts
import all LeidenQuality.Deterministic
import all LeidenQuality.Envelope
import all LeidenQuality.Equality
import all LeidenQuality.Examples
import all LeidenQuality.Extensions
import all LeidenQuality.Extremal
import all LeidenQuality.Four
import all LeidenQuality.Grid
import all LeidenQuality.HubGrid
import all LeidenQuality.Incidence
import all LeidenQuality.Insertion
import all LeidenQuality.Leaves
import all LeidenQuality.Lower
import all LeidenQuality.Margin
import all LeidenQuality.Matching
import all LeidenQuality.Moves
import all LeidenQuality.Orders
import all LeidenQuality.Padding
import all LeidenQuality.Pools
import all LeidenQuality.Realization
import all LeidenQuality.Regular
import all LeidenQuality.Resolution
import all LeidenQuality.Sparsity
import all LeidenQuality.Star
import all LeidenQuality.Threshold
import all LeidenQuality.Traps
import all LeidenQuality.Visits
import all LeidenQuality.Weighted
import all Palomar.Solution

/-! # Axiom audit for library declarations and the comparison theorems -/

open Lean Elab Command

namespace Audit

elab "#audit" : command => do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`LeidenQuality).isPrefixOf m || m == `Palomar.Solution then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!allowed.contains ·) then
          throwError m!"{c} uses nonstandard axioms in {axs}"
        if (`Quality).isPrefixOf c && !c.isInternal then
          logInfo m!"{c} uses {axs}"

end Audit

#audit
