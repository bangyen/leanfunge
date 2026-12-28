/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Tests.ArrayGrid
public import Tests.Cli
public import Tests.Completeness
public import Tests.DecimalOutput
public import Tests.Direction
public import Tests.Examples
public import Tests.Grid
public import Tests.Invariance
public import Tests.Memory
public import Tests.Output
public import Tests.Parser
public import Tests.Random
public import Tests.Run
public import Tests.Stack
public import Tests.Step
public import Tests.StepOps
public import Tests.Termination

/-!
# Test Suite Aggregator

This root test module gathers all LeanFunge test modules under one import
target, making CI and local verification commands simpler.
-/
