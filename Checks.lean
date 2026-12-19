module

import all Solution
import all Maximal
import all Maximal.Basic
import all Maximal.Blocks
import all Maximal.Corner
import all Maximal.CornerLower
import all Maximal.CornerUpper
import all Maximal.Counting
import all Maximal.Cuts
import all Maximal.Embedding
import all Maximal.Exponent
import all Maximal.Factorial
import all Maximal.Force
import all Maximal.Grid
import all Maximal.GridBound
import all Maximal.GridBoundChoice
import all Maximal.GridBoundForce
import all Maximal.GridBoundLayout
import all Maximal.GridInterleave
import all Maximal.GridRate
import all Maximal.Iteration
import all Maximal.Lower
import all Maximal.LowerBad
import all Maximal.LowerCore
import all Maximal.LowerCount
import all Maximal.LowerDensity
import all Maximal.LowerEquality
import all Maximal.LowerEvents
import all Maximal.LowerMark
import all Maximal.LowerOccupancy
import all Maximal.LowerProduct
import all Maximal.LowerRate
import all Maximal.LowerScatter
import all Maximal.LowerTree
import all Maximal.Mass
import all Maximal.Maxima
import all Maximal.Parameters
import all Maximal.Results
import all Maximal.Row
import all Maximal.Scale
import all Maximal.Split
import all Maximal.Transfer
import all Maximal.TransferLimits
import all Maximal.TransferLimitsJoin
import all Maximal.TransferLower
import all Maximal.TransferUpper
import all Maximal.Typical
import all Maximal.Upper
import all Maximal.Window
import all Maximal.WindowAverage
import all Maximal.WindowChoice
import all Maximal.WindowDefs
import all Maximal.WindowDepth
import all Maximal.WindowEntropy
import all Maximal.WindowLengths
import all Maximal.WindowLevel
import all Maximal.WindowRounding
import all Maximal.WindowSplit
import all Maximal.WindowWalk

#check Maximal.growth
#print axioms Maximal.growth
#check Maximal.mem_avoid_iff
#print axioms Maximal.mem_avoid_iff
#check Maximal.least_base
#print axioms Maximal.least_base
#check Maximal.least_uniform
#print axioms Maximal.least_uniform
#check Maximal.least_slope
#print axioms Maximal.least_slope
#check Maximal.FH_limit
#print axioms Maximal.FH_limit
#check Maximal.SW_limit
#print axioms Maximal.SW_limit
#check Maximal.theorem_one
#print axioms Maximal.theorem_one
#check Maximal.theorem_two
#print axioms Maximal.theorem_two
#check Maximal.factorial_exponents
#print axioms Maximal.factorial_exponents
#check Maximal.typical_tail
#print axioms Maximal.typical_tail
#check Maximal.typical_exponents
#print axioms Maximal.typical_exponents
#check Maximal.maximal_exponents
#print axioms Maximal.maximal_exponents
#check Maximal.comparison
#print axioms Maximal.comparison
#check Maximal.grid_averages
#print axioms Maximal.grid_averages
#check Maximal.Lower.occupiedMean_eq
#print axioms Maximal.Lower.occupiedMean_eq
#check Maximal.Lower.max_occupiedMean
#print axioms Maximal.Lower.max_occupiedMean
#check Maximal.scale
#print axioms Maximal.scale
#check Maximal.grid_upper
#print axioms Maximal.grid_upper
#check Maximal.full_grid_rate
#print axioms Maximal.full_grid_rate
#check Maximal.Lower.log_lower_of_cells
#print axioms Maximal.Lower.log_lower_of_cells
#check Maximal.Lower.grid_of_density_gt
#print axioms Maximal.Lower.grid_of_density_gt
#check Maximal.Lower.FH_of_density_gt
#print axioms Maximal.Lower.FH_of_density_gt
#check Maximal.Lower.occupied_limits
#print axioms Maximal.Lower.occupied_limits
#check Maximal.Lower.full_iff_density
#print axioms Maximal.Lower.full_iff_density
#check Maximal.Lower.scattered_threshold
#print axioms Maximal.Lower.scattered_threshold
#check Maximal.Lower.scattered_exponents
#print axioms Maximal.Lower.scattered_exponents

#check Maximal.scale_equality
#print axioms Maximal.scale_equality
#check Maximal.Lower.pair_count
#print axioms Maximal.Lower.pair_count
#check Maximal.Lower.sum_pairs
#print axioms Maximal.Lower.sum_pairs
#check Maximal.Lower.expected_ones
#print axioms Maximal.Lower.expected_ones
#check Maximal.Lower.density_FH_floor
#print axioms Maximal.Lower.density_FH_floor
#check Maximal.Lower.density_FH
#print axioms Maximal.Lower.density_FH
#check Maximal.Window.telescope
#print axioms Maximal.Window.telescope
#check Maximal.Window.average_bound
#print axioms Maximal.Window.average_bound
#check Maximal.rational_discrepancy
#print axioms Maximal.rational_discrepancy
#check Maximal.real_discrepancy_bound
#print axioms Maximal.real_discrepancy_bound
#check Maximal.select_rows
#print axioms Maximal.select_rows
#check Maximal.cut_step
#print axioms Maximal.cut_step
#check Maximal.iterate_cuts
#print axioms Maximal.iterate_cuts
#check Maximal.block_family
#print axioms Maximal.block_family
#check Maximal.upper_count_rate
#print axioms Maximal.upper_count_rate
#check Maximal.Lower.scattered_density
#print axioms Maximal.Lower.scattered_density
#check Maximal.Lower.scattered_lower
#print axioms Maximal.Lower.scattered_lower

open Lean in
run_cmd do
  let env ← getEnv
  if (env.getModuleIdx? `Challenge).isSome then throwError "proof imports Challenge"
  for file in ← (System.FilePath.mk "Maximal").readDir do
    if file.path.extension == some "lean" then
      let name := `Maximal ++ (file.path.fileStem.getD "").toName
      if (env.getModuleIdx? name).isNone then throwError "missing module {name}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut count : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if mod.module == `Solution || (`Maximal).isPrefixOf mod.module then
      unless mod.importAll do
        throwError "missing private declarations for {mod.module}"
      count := count + 1
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} depends on unexpected dependency {ax}"
        checked := checked + 1
  unless count == 59 && checked != 0 do
    throwError "incomplete audit ({count} modules, {checked} declarations)"
  logInfo m!"Checked {checked} declarations across {count} modules."
