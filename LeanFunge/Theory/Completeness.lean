/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.ColumnInput
public import LeanFunge.Theory.Completeness.ColumnRun
public import LeanFunge.Theory.Completeness.Encodable
public import LeanFunge.Theory.Completeness.Enumerable
public import LeanFunge.Theory.Completeness.Layout
public import LeanFunge.Theory.Completeness.LayoutBlock
public import LeanFunge.Theory.Completeness.LayoutBoot
public import LeanFunge.Theory.Completeness.LayoutBootCells
public import LeanFunge.Theory.Completeness.LayoutCells
public import LeanFunge.Theory.Completeness.LayoutCorridor
public import LeanFunge.Theory.Completeness.LayoutInput
public import LeanFunge.Theory.Completeness.LayoutRouting
public import LeanFunge.Theory.Completeness.LayoutRows
public import LeanFunge.Theory.Completeness.LayoutSimulation
public import LeanFunge.Theory.Completeness.LayoutSimulationNormalize
public import LeanFunge.Theory.Completeness.LoopCompile
public import LeanFunge.Theory.Completeness.LoopProgram
public import LeanFunge.Theory.Completeness.Minsky
public import LeanFunge.Theory.Completeness.PairEncoding
public import LeanFunge.Theory.Completeness.PrimrecData
public import LeanFunge.Theory.Completeness.PrimrecLayout
public import LeanFunge.Theory.Completeness.PrimrecStep
public import LeanFunge.Theory.Completeness.Routing
public import LeanFunge.Theory.Completeness.TwoCounter
public import LeanFunge.Theory.Completeness.Undecidable
public import LeanFunge.Theory.Completeness.Universal

/-!
# Turing Completeness Aggregator

This module aggregates the Turing-completeness development behind a single
import. Partial recursive functions are compiled to two-counter machines
(`LoopProgram`, `LoopCompile`, `Minsky`), and two-counter machines to Befunge
playfields that carry both counters in one stack value `2^c1 * 3^c2`.
-/
