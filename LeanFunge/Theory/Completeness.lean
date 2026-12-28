/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanFunge.Theory.Completeness.ColumnInput
import LeanFunge.Theory.Completeness.ColumnRun
import LeanFunge.Theory.Completeness.Encodable
import LeanFunge.Theory.Completeness.Enumerable
import LeanFunge.Theory.Completeness.Layout
import LeanFunge.Theory.Completeness.LayoutBlock
import LeanFunge.Theory.Completeness.LayoutBoot
import LeanFunge.Theory.Completeness.LayoutBootCells
import LeanFunge.Theory.Completeness.LayoutCells
import LeanFunge.Theory.Completeness.LayoutCorridor
import LeanFunge.Theory.Completeness.LayoutInput
import LeanFunge.Theory.Completeness.LayoutRouting
import LeanFunge.Theory.Completeness.LayoutRows
import LeanFunge.Theory.Completeness.LayoutSimulation
import LeanFunge.Theory.Completeness.LayoutSimulationNormalize
import LeanFunge.Theory.Completeness.LoopCompile
import LeanFunge.Theory.Completeness.LoopProgram
import LeanFunge.Theory.Completeness.Minsky
import LeanFunge.Theory.Completeness.PairEncoding
import LeanFunge.Theory.Completeness.PrimrecData
import LeanFunge.Theory.Completeness.PrimrecLayout
import LeanFunge.Theory.Completeness.PrimrecStep
import LeanFunge.Theory.Completeness.Routing
import LeanFunge.Theory.Completeness.TwoCounter
import LeanFunge.Theory.Completeness.Undecidable
import LeanFunge.Theory.Completeness.Universal

/-!
# Turing Completeness Aggregator

This module aggregates the Turing-completeness development behind a single
import. Partial recursive functions are compiled to two-counter machines
(`LoopProgram`, `LoopCompile`, `Minsky`), and two-counter machines to Befunge
playfields that carry both counters in one stack value `2^c1 * 3^c2`.
-/
