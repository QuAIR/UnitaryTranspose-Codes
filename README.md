# Optimal Number of Queries for Deterministic and Exact Unitary Transposition

Lean 4 formalization of **Theorem 1** in the manuscript by Lei Zhang, Ziao Tang and Xin Wang. The main declaration is [`Transpose.Paper.theorem1`](Transpose/Endpoints/Theorem1.lean). All Lean results below are available through [`import Results`](Results.lean).

Given only forward calls to an unknown $d$-dimensional unitary $U$, a fixed-order circuit must apply $U^{\mathsf T}$ exactly, even to data entangled with a reference. For each $U$, the final workspace must be independent of the input. Its allowed dependence on $U$ gives two different query costs.

| Output requirement | Least cost | Limit after division by $d\ln d$ |
| --- | --- | --- |
| One fixed zero state up to a phase depending on $U$ | $Q_{\rm cl}(d)$, [`Transpose.Paper.clean`](Transpose/Endpoints/Admissible.lean) | $1/2$ |
| Any unit vector $e(U)$, equivalently the exact data channel | $Q_{\rm env}(d)$, [`Transpose.Paper.channel`](Transpose/Endpoints/Admissible.lean) | $1/4$ |

For **every integer $d\ge2$**, both minima are attained, even under the restriction to $\mathrm{SU}(d)$, and

$$
0<Q_{\rm env}(d)\le Q_{\rm cl}(d)\le 2(d-1)d+1.
$$

The ratio $Q_{\rm cl}(d)/Q_{\rm env}(d)$ tends to $2$ along **all** integer dimensions. The finite upper bound certifies existence. The factor of two describes the limit.

[Build](#build-and-inspect) · [Python checks](#reproducing-the-checks-in-appendices-c-and-e) · [Quantitative bounds](#quantitative-route) · [Circuit model](#circuits-references-and-exact-costs) · [Proof guide](#proof-guide-by-manuscript-label)

## Build and inspect

Install [Git](https://git-scm.com/) and [Elan](https://github.com/leanprover/elan). Run these commands at the repository root in a POSIX shell. The first build needs network access for missing packages and artifacts. Lake reads the committed [manifest](lake-manifest.json) and [toolchain](lean-toolchain). The two library targets in [lakefile.toml](lakefile.toml) build the complete project and its import entry point.

```sh
lake build
lake env lean Tests/Public.lean
```

Try this in a Lean file in the package.

```lean
import Results

#check Transpose.Paper.theorem1
#check Transpose.Paper.optimal_costs
#check Transpose.Paper.special
#check Transpose.estimates_at
#check Transpose.lower_explicit
#check Transpose.exact_with_reference
#print axioms Transpose.Paper.theorem1
```

| Dependency | Pinned version |
| --- | --- |
| Lean | [v4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) |
| Mathlib | [v4.37.0](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` |
| Lean-QuantumAlg | [3.5.2](https://github.com/QudeLeap/Lean-QuantumAlg/releases/tag/3.5.2) at [`0ba5afae06907ee2cdda0f16b340c6902b071df1`](https://github.com/QudeLeap/Lean-QuantumAlg/tree/0ba5afae06907ee2cdda0f16b340c6902b071df1) |

### Focused checks

```sh
lake env lean Tests/Model.lean
lake env lean Tests/Execution.lean
lake env lean Tests/Boundary.lean
lake lint --builtin-only Results
lake env leanchecker -v Results Transpose.Endpoints
```

[Public](Tests/Public.lean) checks the statements and prints transitive axiom dependencies. The main theorem uses `propext`, `Classical.choice` and `Quot.sound`. [Model](Tests/Model.lean) builds the slot recursion and the two endpoint tests independently in coordinates. [Execution](Tests/Execution.lean) tests the layout and oracle event count. [Boundary](Tests/Boundary.lean) tests relative phases, the transpose on a reference, unequal feasible sets, diagram boundaries, collisions, integer cutoffs and both thresholds. The lint command targets the entry point. The kernel checker replays declarations from the entry point and the project's endpoint modules against compiled imports.

## Reproducing the checks in Appendices C and E

Run these commands from the repository root. The scripts run independently of Lean. Only the first command requires SymPy. The checks passed with Python 3.11.14 and SymPy 1.14.0, and with Python 3.12.3 and SymPy 1.12.

```sh
python verification/check_excursion.py
python verification/check_chains.py
python verification/check_chains.py --csv
```

**Appendix C.5** (`subsec:scalar`). [check_excursion.py](verification/check_excursion.py) uses exact rational arithmetic to check the five-point identity, the eleven windows and the polynomial signs in the [scalar inequality for one excursion](#exact-scalar-inequalities). On success it prints `All rational sign tests passed.` followed by the subdivision counts. The Lean proof checks its own rational bounds, so its subdivisions can differ.

**Appendix E.3** (`subsec:certificates`). [check_chains.py](verification/check_chains.py) reads the 254 nonzero entries of Table II (`tab:chains`) from [chains.csv](verification/chains.csv). It reconstructs the 13 chains by reflection and checks all 109,400 cuts using integer arithmetic (`eqn:integer-join`, `eqn:reflection-identity`). It uses only the Python standard library.

The `--csv` option prints the 13 points in Fig. 10 (`fig:budgets`) with the header `d,q`. Each chain certifies a feasible reset budget $q=Nd+1$ where $N$ is the number of joins. For example, the row `1024,6145` gives $Q_{\rm cl}(1024)\le 6145$. These finite upper bounds are independent of the Lean proof of Theorem 1.

## What the theorem says in Lean

[`Transpose.queries`](Transpose/Endpoints/Optimum.lean) uses the least feasible natural number on the domain $d\ge2$. It is defined to be zero outside this domain. In an `IsLeast` proof, the first component supplies an implementation and the second compares it with every feasible count.

| Theorem 1 (`thm:main`) | Formal statement |
| --- | --- |
| Both costs exist and are attained | [`Transpose.queries_spec`](Transpose/Endpoints/Optimum.lean), [`Transpose.Paper.minima`](Transpose/Endpoints/Theorem1.lean), [`Transpose.Paper.finite_costs`](Transpose/Endpoints/Theorem1.lean) |
| Restricting the promise keeps the entire sets | [`Transpose.Paper.special`](Transpose/Endpoints/Admissible.lean), [`Transpose.Paper.cleanSU_eq`](Transpose/Endpoints/Admissible.lean), [`Transpose.Paper.channelSU_eq`](Transpose/Endpoints/Admissible.lean) |
| The same two minima under $\mathrm{SU}(d)$ | [`Transpose.Paper.minima_special`](Transpose/Endpoints/Theorem1.lean) |
| Normalized costs (`eqn:limits`) and ratio | [`Transpose.reset_limit`](Transpose/Endpoints/Limits.lean), [`Transpose.free_limit`](Transpose/Endpoints/Limits.lean), [`Transpose.cost_ratio`](Transpose/Endpoints/Limits.lean) |
| Existential statement of both minima for general unitaries and all three limits | [`Transpose.Paper.optimal_costs`](Transpose/Endpoints/Theorem1.lean) |
| Least event counts for the actual library sequences | [`Transpose.Paper.least_events`](Transpose/Endpoints/Physical.lean), [`Transpose.Paper.counted_costs`](Transpose/Endpoints/Theorem1.lean) |

### Quantitative route

Put $X=\ln d$ and let $n$ be the unique natural number with $n^3\le X<(n+1)^3$. The left inequalities hold for $X\ge100$. All four inequalities hold together for $n\ge10^6$, equivalently $X\ge10^{18}$ by [`Transpose.Paper.upper_threshold`](Transpose/Endpoints/Physical.lean).

$$
\begin{aligned}
 X/2-2\ln X-14 &\le Q_{\rm cl}(d)/d \le X/2+10^{11}n,\\
 X/4-\tfrac{7}{4}\ln X-22 &\le Q_{\rm env}(d)/d \le X/4+(5\cdot10^{10}+2)n.
\end{aligned}
$$

[`Transpose.Lower.reset_ratio`](Transpose/Lower/Bounds.lean) and [`Transpose.Lower.free_ratio`](Transpose/Lower/Bounds.lean) apply to **every feasible count**. [`Transpose.lower_explicit`](Transpose/Endpoints/Rates.lean) specializes them to the minima. [`Transpose.reset_construction`](Transpose/Endpoints/Rates.lean) and [`Transpose.free_construction`](Transpose/Endpoints/Rates.lean) supply witnesses with the actual terminal clocks. [`Transpose.Paper.sequences_at`](Transpose/Endpoints/Physical.lean) gives the two implementations as counted sequences. [`Transpose.estimates_at`](Transpose/Endpoints/Rates.lean) combines the four estimates with a supplied bracket, and [`Transpose.Paper.rates`](Transpose/Endpoints/Physical.lean) states `eqn:rate-cl` and `eqn:rate-env` in the displayed units.

Appendix C.10 (`subsec:formal`) and [`Transpose.lower_explicit`](Transpose/Endpoints/Rates.lean) both give the lower bounds for $X = \ln d \ge 100$. [`Transpose.estimates`](Transpose/Endpoints/Limits.lean) combines the bounds. [`Transpose.bracket_error`](Transpose/Endpoints/Limits.lean) and [`Transpose.iterated_log_error`](Transpose/Endpoints/Limits.lean) prove $n/X\to0$ and $(\ln X)/X\to0$. [`Transpose.limit_of_bounds`](Transpose/Endpoints/Limits.lean) gives both limits by squeezing. The ratio then follows by division.

## Circuits, references and exact costs

The tensor order is memory first, data second. [`Transpose.Realizes`](Transpose/Model/Basic.lean) fixes the count $q$, the finite workspaces and the known isometries before it quantifies over the device. The initial frame uses zero calls. Each successor applies $I\otimes U$ followed by a known isometry (`eqn:realizes`). Workspace growth is allowed. [`Transpose.Feasible`](Transpose/Model/Basic.lean) asks for a single circuit satisfying [`Transpose.Exact`](Transpose/Model/Basic.lean) for the chosen [`Transpose.EndRule`](Transpose/Model/Basic.lean). The physical model excludes postselection, controlled access to the unknown device, and calls to its adjoint or conjugate. A product with $\bar U$ on the logical input in [`Transpose.Paths.Eval.realized`](Transpose/Paths/Eval/Run.lean) is an analytical device.

* **Output and reference.** [`Transpose.data_iff`](Transpose/Model/Channel.lean) reduces equality of all output matrices to the Gram identity `eqn:choi`. [`Transpose.choi_target`](Transpose/Model/Channel.lean) and [`Transpose.target_choi`](Transpose/Model/Channel.lean) give the two directions of `eqn:output`. For each unitary the same normalized $e(U)$ works for every input. [`Transpose.exact_with_reference`](Transpose/Model/Reference.lean) allows arbitrary module-valued coefficients. [`Transpose.traceMemory_block`](Transpose/Model/Mixed.lean) and [`Transpose.Paper.channel_with_reference`](Transpose/Endpoints/Admissible.lean) give the equivalent matrix test for all finite references, including entangled mixed inputs.
* **Reset and phase.** [`Transpose.reset_to`](Transpose/Model/Reference.lean) sends any fixed normalized reset vector to the prescribed state by a known terminal unitary. [`Transpose.Realizes.homogeneous`](Transpose/Model/Special.lean), [`Transpose.special_factor`](Transpose/Model/Special.lean) and [`Transpose.phase_shift`](Transpose/Model/Special.lean) absorb $z^q\overline z$ when $U=zV$ and $\det V=1$. This formula also covers $q=0$. [`Transpose.exact_special_iff`](Transpose/Model/Special.lean) preserves the same circuit. [`Transpose.Paper.no_zero`](Transpose/Endpoints/Admissible.lean) rules out zero calls for $d\ge2$.
* **Preparation and branches.** [`Transpose.Execution.serialize`](Transpose/Execution/Parallel.lean) and [`Transpose.Execution.Process.parallel_layer`](Transpose/Execution/Parallel.lean) count all calls in a parallel layer. [`Transpose.Execution.store_input`](Transpose/Execution/Parallel.lean), [`Transpose.Execution.prepare_then`](Transpose/Execution/Parallel.lean) and [`Transpose.Execution.preparation_width`](Transpose/Execution/Network.lean) account for preparation while protecting the input. [`Transpose.Execution.Process.instrument`](Transpose/Execution/Kraus.lean) records a finite Kraus outcome coherently, [`Transpose.Execution.record_trace`](Transpose/Execution/Kraus.lean) recovers the channel, and [`Transpose.Execution.postpone_discard`](Transpose/Execution/Discard.lean) moves a trace to the end. [`Transpose.Execution.padded_data`](Transpose/Execution/Network.lean) and [`Transpose.Execution.free_pad`](Transpose/Execution/Network.lean) keep dummy outputs in memory. This padding argument applies to the variable-environment task.

### Lean-QuantumAlg interface

The implementation uses the public [OracleModel](https://github.com/QudeLeap/Lean-QuantumAlg/blob/3.5.2/QuantumAlg/Core/Base/Oracle/Model.lean) and [UnitarySequence](https://github.com/QudeLeap/Lean-QuantumAlg/blob/3.5.2/QuantumAlg/Core/Base/UnitaryCircuit/Sequence.lean) interfaces. [`Transpose.Execution.gates`](Transpose/Execution/Wires.lean) contains arbitrary known unitaries on the two wires. [`Transpose.Execution.device`](Transpose/Execution/Wires.lean) has a single forward query token, interpreted using the external unitary. [`Transpose.Execution.Legal`](Transpose/Execution/Ledger.lean) selects sequences in fixed slot order. [`Transpose.Execution.Available`](Transpose/Execution/Bridge.lean) uses their [`Transpose.Execution.calls`](Transpose/Execution/Ledger.lean) and [`Transpose.Execution.Output`](Transpose/Execution/Bridge.lean) tests.

| Check | Formal bridge |
| --- | --- |
| Reindex the physical layout as `Fin m × Fin d` and act on the data wire | [`Transpose.Execution.coordinates`](Transpose/Execution/Wires.lean), [`Transpose.Execution.matrix_query`](Transpose/Execution/Operators.lean), [`Transpose.Execution.run_next`](Transpose/Execution/Slots.lean) |
| Extend each known isometry on its active subspace to a unitary on a common layout | [`Transpose.Execution.padded_gate`](Transpose/Execution/Padding.lean), [`Transpose.Execution.compile_padded`](Transpose/Execution/Slots.lean), [`Transpose.Execution.compile`](Transpose/Execution/Slots.lean) |
| Preserve the same sequence with an untouched reference | [`Transpose.Execution.Process.toSequence_with_reference`](Transpose/Execution/Network.lean) |
| Read `ResourcePool.count` from `eventCost` and match occurrences in `eventTrace` | [`Transpose.Execution.calls_eq_trace`](Transpose/Execution/Ledger.lean), [`Transpose.Execution.calls_next`](Transpose/Execution/Ledger.lean) |
| Read the restricted matrix back into fixed slots | [`Transpose.Execution.Legal.realizes`](Transpose/Execution/Slots.lean), [`Transpose.Execution.Available.toFeasible`](Transpose/Execution/Bridge.lean) |
| Preserve the entire set of feasible counts both ways | [`Transpose.Execution.feasible_iff`](Transpose/Execution/Bridge.lean), [`Transpose.Execution.feasible_counts`](Transpose/Execution/Bridge.lean) |

## Proof guide by manuscript label

The numbered results share one counter. A **construction** yields an actual feasible count. A **comparison** applies to every feasible circuit, independently of how it was obtained. The entries marked **separate** are additional checked statements that clarify the model or expose the manuscript's intermediate formulation. They need not occur as direct calls in the proof term of Theorem 1.

### Appendix A · marked diagrams

A parent is a nonincreasing sequence of column heights. The mark identifies a prospective cell. [`Transpose.Cells.seed`](Transpose/Cells/Basic.lean), [`Transpose.Cells.Level`](Transpose/Cells/Resolution.lean), [`Transpose.Cells.Legal`](Transpose/Cells/Basic.lean) and [`Transpose.Cells.Valid.gap`](Transpose/Cells/Columns.lean) implement the $d-1$ seed, the time and width constraints, the first legal empty column and separation at least two. [`Transpose.Cells.prob`](Transpose/Cells/Basic.lean), [`Transpose.Cells.prob_pos`](Transpose/Cells/Columns.lean), [`Transpose.Cells.prob_zero`](Transpose/Cells/Columns.lean) and [`Transpose.Cells.prob_sum`](Transpose/Freeze/Prob.lean) give the normalized weights (`eqn:prob`). The trace computation uses [`Transpose.Paths.trace_shift`](Transpose/Paths/TraceLaw.lean) and [`Transpose.Paths.Law`](Transpose/Paths/TraceLaw.lean) (`eqn:trace-law`).

| Label | What is proved |
| --- | --- |
| 2 `thm:compile` | **Separate, sufficient conditions.** [`Transpose.Paper.compile`](Transpose/Endpoints/Circuits.lean) gives both physical endpoints. [`Transpose.Schedule.Run.law`](Transpose/Compiler/Mass.lean) conserves nonnegative mass and support. [`Transpose.Schedule.OnLevel.conditional_iff`](Transpose/Compiler/Parents.lean) derives the finite mixture from the conditional law at each occupied parent. [`Transpose.Schedule.Run.free_on_parents`](Transpose/Compiler/Parents.lean) and [`Transpose.Schedule.Run.reset`](Transpose/Compiler/Schedule.lean) compile the respective terminal weights. |
| 3 `thm:dual` | **Comparison.** [`Transpose.Cells.Dual`](Transpose/Cells/Dual.lean) includes both one-path moves and the two-path inequalities `eqn:dual`. [`Transpose.Cells.Dual.reset`](Transpose/Cells/Comparison.lean) and [`Transpose.Cells.Dual.free`](Transpose/Cells/Comparison.lean) provide the inequalities used by the lower bounds. [`Transpose.Paper.reset_comparison`](Transpose/Endpoints/Circuits.lean) combines $q=(k-1)d+1$ and the same rectangle for all tests with the phase law $\omega(U)=(\det U)^{k-1}\omega(I)$ (`eqn:reset-phase`). [`Transpose.Paper.free_comparison`](Transpose/Endpoints/Circuits.lean) sums over legal marks and allows the parent to depend on the test. |
| 4 `prop:exactflow` | **Alternative derivation for the main proof.** The construction direction uses item 2. [`Transpose.Paths.Eval.feasible`](Transpose/Paths/Eval/Feasible.lean) and [`Transpose.Paths.Eval.Reach.compare`](Transpose/Paths/ReadTransfer.lean) read an arbitrary circuit directly for item 3. The full converse classification by schedules, the full-first-column condition and the identification of record weights with irreducible Haar norms remain outside the theorem proved here. |
| 5 `lem:alignment` | **Alignment.** [`Transpose.Compiler.align_family`](Transpose/Compiler/Alignment.lean) gives one isometry for the entire family when the target dimension suffices. [`Transpose.Compiler.align_family_padded`](Transpose/Compiler/Alignment.lean) handles a smaller target. [`Transpose.Compiler.transport_frames`](Transpose/Compiler/Embed.lean) and [`Transpose.Compiler.bridge_of_le`](Transpose/Compiler/Alignment.lean) implement the frame versions. |

[`Transpose.Paths.Exchange.block_formula`](Transpose/Paths/SwapBlock.lean), [`Transpose.Paths.Sector.pair`](Transpose/Paths/SectorPair.lean) and [`Transpose.Paths.local_rules`](Transpose/Paths/SectorTower.lean) derive the signed two-path rotation and local rules (`eqn:swap-form`, `eqn:rotation`, `eqn:twodiag`). The clocked constructions in the main proof use [`Transpose.Compiler.Flow`](Transpose/Compiler/Flow.lean) and [`Transpose.Compiler.Path.terminal`](Transpose/Compiler/Path.lean) for Gram kernels (`eqn:environment-gram`, `eqn:gram-clock`).

**Reading a circuit.** The manuscript uses `eqn:kernel-coefficients`, `eqn:twirled-kernel` and `eqn:twirled-block` to recover a schedule. For the comparison in item 3, [`Transpose.Paths.Eval.Gram`](Transpose/Paths/Eval/Gram.lean) takes a Haar average of products of matrix entries. [`Transpose.Paths.Eval.read`](Transpose/Paths/Eval/Functional.lean) uses these Gram matrices to define a linear functional. [`Transpose.Paths.Eval.read_nonneg`](Transpose/Paths/Eval/Functional.lean), [`Transpose.Paths.Eval.read_query`](Transpose/Paths/Eval/Call.lean) and [`Transpose.Paths.Resolution.terminal`](Transpose/Cells/ReadFinal.lean) give the comparison consequences of `eqn:tworeads` and `eqn:ro-terminal`.

### Appendix B · exact constructions

In the full sweeps $N$ counts joins. Horizontal and vertical moves each consume one call. The time at a cell $(i,x,y)$ is $id+d+1-x-y$. In the short sweeps the size of the frozen part determines the time offset.

| Label | What is proved |
| --- | --- |
| 6 `lem:exit-cut` | **Exit cuts.** [`Transpose.Sweep.rotation`](Transpose/Pulse/Sweep/Array.lean) treats the signed array update (`eqn:transport`). [`Transpose.Sweep.cut`](Transpose/Pulse/Sweep/Cut.lean) and [`Transpose.Sweep.norm`](Transpose/Pulse/Sweep/Cut.lean) give `eqn:exitcut` at every integer cut $1\le z\le d$ and conservation of the total squared norm. [`Transpose.Sweep.join_iff`](Transpose/Pulse/Sweep/Cut.lean) implements the prefix criterion `eqn:join`. |
| 7 `prop:clock` | **Construction.** [`Transpose.Pulse.atom`](Transpose/Pulse/Atom.lean) and [`Transpose.Pulse.atom_exit`](Transpose/Pulse/Atom.lean) give `eqn:atom` and its cuts. [`Transpose.Pulse.Program.exact_clock`](Transpose/Pulse/Schedule.lean) accounts for the boundaries in `eqn:clock`. [`Transpose.Pulse.reset_chain`](Transpose/Pulse/Compiled.lean) ends at $Nd+1$. For a last atom at $1\le b\le d$, [`Transpose.Pulse.prefix_flow`](Transpose/Pulse/Compiled.lean) and [`Transpose.Pulse.partialExit`](Transpose/Pulse/Compiled.lean) give weights $o_{d-h}^2$ on the marked column of height $0\le h\le d-b$ after $N+1$ full columns, at times $Nd+1+h$. |
| 8 `lem:chains` | **Both chains.** Under the upper threshold, [`Transpose.Pulse.quantitative_chain`](Transpose/Pulse/Asymptotic.lean) reaches $d$. For each $1\le C\le n$, [`Transpose.Pulse.quantitative_interior`](Transpose/Pulse/Interior.lean) gives **one** $N$ before quantifying over all $1\le b\le d$ with $d\le C(d-b)$. Its budget is $Nd+1\le d(X/4+5\cdot10^{10}n)$. |
| 9 `cor:reset` | **Reset upper bound and existence.** [`Transpose.reset_construction`](Transpose/Endpoints/Rates.lean) gives the sharper asymptotic construction. Consecutive connectors in [`Transpose.Pulse.all_dimensions`](Transpose/Pulse/Chain.lean) and [`Transpose.feasible_all`](Transpose/Endpoints/Upper.lean) work for every $d\ge2$. Relaxing the output condition gives the other existence claim. |
| 10 `lem:short` | **One physical sweep.** For $1000\le m<d$, [`Transpose.Freeze.History`](Transpose/Freeze/History.lean) records the separated frozen heights and [`Transpose.Freeze.Sweep.Ready`](Transpose/Freeze/Ready.lean) the support and mass hypotheses. [`Transpose.Freeze.Sweep.Ready.inlet`](Transpose/Freeze/Ready.lean) and [`Transpose.Freeze.Sweep.Ready.outlet`](Transpose/Freeze/Ready.lean) prove `eqn:physicalcuts` with additive error $1/(10m)$ and factor $24/25$. [`Transpose.Freeze.Sweep.Ready.short`](Transpose/Freeze/Emit.lean) routes a supplied input through this stage. [`Transpose.Freeze.Sweep.Ready.empty_law`](Transpose/Freeze/EmptyStage.lean) and [`Transpose.Freeze.Sweep.Ready.empty_support`](Transpose/Freeze/EmptyStage.lean) cover an empty list and internal zeros. |
| 11 `prop:env` | **Channel upper bound.** [`Transpose.Freeze.program_of_chain`](Transpose/Freeze/Asymptotic.lean), [`Transpose.Freeze.Program.path`](Transpose/Freeze/Compile.lean) and [`Transpose.Freeze.Program.compiles`](Transpose/Freeze/Compile.lean) turn the partial chain and short stages into one circuit. [`Transpose.free_construction`](Transpose/Endpoints/Rates.lean) charges all $Nd+1+S_j$ calls with $S_j\le2d$ by [`Transpose.Freeze.short_linear`](Transpose/Freeze/Schedule.lean). |

**From a continuous picture to integer cuts.** The phase filter and group delay in `eqn:delaynorm` and `eqn:filter` motivate the displacement. The proof works with finite sums and inequalities. [`Transpose.Pulse.shape_exists`](Transpose/Pulse/Count.lean) chooses the mesh, [`Transpose.Pulse.Shape.ramp`](Transpose/Pulse/Window.lean) and [`Transpose.Pulse.Shape.margin`](Transpose/Pulse/Window.lean) control the window (`eqn:ramp`, `eqn:window`, `eqn:pulsebudget`). [`Transpose.Pulse.round_lower`](Transpose/Pulse/Grid.lean) and [`Transpose.Pulse.round_upper`](Transpose/Pulse/Grid.lean) bound integer rounding (`eqn:round`). [`Transpose.Pulse.Mesh.cut`](Transpose/Pulse/Cut.lean), [`Transpose.Pulse.Mesh.input_join`](Transpose/Pulse/Join.lean) and [`Transpose.Pulse.Shape.edge_cover`](Transpose/Pulse/Count.lean) connect the knots and the ends (`eqn:knotcut`, `eqn:edgecover`).

**Conservation at a frozen column.** [`Transpose.Freeze.History.share_step`](Transpose/Freeze/History.lean), [`Transpose.Freeze.compensation`](Transpose/Freeze/Basic.lean), [`Transpose.Freeze.Sweep.delivery_eq`](Transpose/Freeze/Carry.lean) and [`Transpose.Freeze.Sweep.Ready.carry_budget`](Transpose/Freeze/Carry.lean) account for the reserved mass, the old shares, and delivery at the new mark (`eqn:compensate`, `eqn:share`, `eqn:delivery`, `eqn:carrytotal`). [`Transpose.Freeze.History.equal_height`](Transpose/Freeze/EmptyStage.lean) and [`Transpose.Freeze.History.first_empty`](Transpose/Freeze/EmptyStage.lean) identify the illegal right mark and the last legal empty column.

**Joining the short stages.** Set $C=12000$. [`Transpose.Freeze.fits_exists`](Transpose/Freeze/Clock.lean) takes the largest $j$ with $4000(2^j+1)\le d$ for $d\ge8000$. [`Transpose.Freeze.Fits.cutoff`](Transpose/Freeze/Clock.lean) licenses $b=d-2^j$. [`Transpose.Freeze.Atom.input_cut`](Transpose/Freeze/Atom.lean) and [`Transpose.Freeze.Atom.output_cut`](Transpose/Freeze/Atom.lean) give `eqn:shortatom`. [`Transpose.Freeze.dyadic_meets`](Transpose/Freeze/Join.lean), [`Transpose.Freeze.bridge_meets`](Transpose/Freeze/Join.lean), [`Transpose.Freeze.terminal_meets`](Transpose/Freeze/Join.lean) and [`Transpose.Freeze.last_three`](Transpose/Freeze/Schedule.lean) include sizes $4000,2000,1000$. [`Transpose.Freeze.entry_time`](Transpose/Freeze/Clock.lean), [`Transpose.Freeze.boundary_time`](Transpose/Freeze/Clock.lean) and [`Transpose.Freeze.total_time`](Transpose/Freeze/Clock.lean) show that each exit of height $h$ has $S_j-h$ calls left. They all finish together.

### Appendix C · comparison for all circuits

[`Transpose.Robin.Bridge.H`](Transpose/Comparison/Weak/BridgeH.lean) is the nondecreasing envelope of the crowded profile (`eqn:profile`, `eqn:fitH`). Integrating its displacement against the logistic density gives the preliminary scores [`Transpose.Robin.Bridge.P`](Transpose/Comparison/Weak/BridgeP.lean) (`eqn:weak-P`). The gap factorization [`Transpose.Robin.Bridge.W_gap`](Transpose/Comparison/Weak/BridgeW.lean) uses [`Transpose.Robin.Bridge.W`](Transpose/Comparison/Weak/BridgeW.lean) (`eqn:weak-W`, `eqn:gapfactor`), which is defined even at coincident positions.

| Label | What is proved |
| --- | --- |
| 12 `def:smooth` | **Definition.** [`Transpose.Paper.ComparisonOn`](Transpose/Comparison/Finite.lean) on `Fin N` includes price and unit slope (`eqn:price`), the product bound (`eqn:cross`), slope difference (`eqn:change`), monotonicity and the quadratic error (`eqn:monodrop`, `eqn:drop`). Both positions in the step belong to the same closed cube. |
| 13 `thm:smooth` | **All sizes.** For $0<\theta\le1$, [`Transpose.Paper.cube_comparison`](Transpose/Comparison/Smooth.lean) gives the witnesses on the cube of radius $2/\theta$ at cost $4+\theta$ with $D_N=128/\theta^2$. [`Transpose.Paper.comparison_for_size`](Transpose/Comparison/Finite.lean) restricts them to every $N$, including zero. |
| 14 `lem:max` | **Finite maximum principle.** [`Transpose.Robin.Fit.maximum`](Transpose/Comparison/Robin/Maximum.lean) orders endpoint transfers between affine functions in a finite family. [`Transpose.Robin.Fit.Hills.exists_solution`](Transpose/Comparison/Robin/System.lean) gives existence for the fitting system (`eqn:fit`). |
| 15 `lem:lineorder` | **Overlapping intervals.** [`Transpose.Robin.Fit.Hills.ordered`](Transpose/Comparison/Robin/Order.lean) compares fits on $[t-2,t+2]$ when the profiles are ordered, the endpoints are in the required order and the two level intervals contain $t$. |
| 16 `prop:response` | **Directional response.** [`Transpose.Paper.planeSet_ae`](Transpose/Comparison/PlaneDeriv.lean) gives a common set of full measure for both directions. [`Transpose.Paper.directional_estimate`](Transpose/Comparison/PlaneDeriv.lean) gives the one-sided lower limit for every allowed choice of points, almost everywhere in the spatial variable (`eqn:Li`, `eqn:response`, `eqn:dini`). [`Transpose.Paper.directional_estimate_iterated`](Transpose/Comparison/PlaneDeriv.lean) gives the iterated quantifiers. |
| 17 `lem:gain` | **Integrated response.** [`Transpose.Robin.Fit.Hills.gain_bound`](Transpose/Comparison/Robin/Gain.lean) proves the half-depth estimate under the intervening top bound (`eqn:gain`). [`Transpose.Robin.Fit.Hills.gain_rev`](Transpose/Comparison/Robin/Band.lean) handles reflection. |
| 18 `thm:weakcross` | **Plane inequality.** For distinct indices and fixed remaining positions, [`Transpose.Paper.weak_cross_liminf`](Transpose/Comparison/PlaneDeriv.lean) proves $W_{ij}^2\le A_{ij}A_{ji}$ almost everywhere in product measure (`eqn:weakcross`). [`Transpose.Paper.plane_eq_rate`](Transpose/Comparison/PlaneDeriv.lean) gives the derivative form [`Transpose.Paper.weak_cross`](Transpose/Comparison/PlaneDeriv.lean). [`Transpose.Paper.rate_edge_eq`](Transpose/Comparison/PlaneDeriv.lean) identifies integrated derivatives with face differences. [`Transpose.Paper.plane_integrals`](Transpose/Comparison/Plane.lean) carries the inequality into the average. |
| 19 `lem:endpoint` | **Excursion.** [`Transpose.Robin.Sig.upper_exit`](Transpose/Comparison/Robin/SigExit.lean) produces a point in the closed interval of an excursion below a local maximum (`eqn:exit`). The endpoints have the same level. Interior contacts and equal positions of the two distinct indices are allowed. [`Transpose.Robin.Pay.lower_exit`](Transpose/Comparison/Robin/PayExit.lean) treats the reflected case. |

#### Exact scalar inequalities

[`Transpose.Robin.cases_all`](Transpose/Scalar/Cases.lean) supplies the scalar estimate used in item 19 (`eqn:sc-goal`, `eqn:sc-depth`, `eqn:sc-test`). The certificates are Lean proofs over the reals with rational constants. Rebuilding them requires no external certificate generator or numerical oracle.

| Left coordinate $u$ | Certificate |
| --- | --- |
| $0<u\le3/2000$ | [`Transpose.Robin.Small.rational`](Transpose/Scalar/SmallCore.lean) proves nonnegativity using the five-point identity (`eqn:positive-functional`). [`Transpose.Robin.small`](Transpose/Scalar/Small.lean) uses the resulting bound to choose between $1/9$ and $2/3$ directly (`eqn:five-point-bound`). |
| $3/2000\le u\le7/100$ | [`Transpose.Robin.middle`](Transpose/Scalar/Middle.lean) applies [`Transpose.Robin.Mid.covered`](Transpose/Scalar/MidBase.lean) to the eleven windows. [`Transpose.Robin.Mid.kernel`](Transpose/Scalar/Dual.lean) supplies the inequality from `eqn:square-completion`. [`Transpose.Robin.Mid.odd_tail`](Transpose/Scalar/LogEnclosure.lean) and [`Transpose.Robin.Mid.enclosed`](Transpose/Scalar/LogEnclosure.lean) bound the odd series for $\operatorname{arctanh}$ through degree $23$ at the [rational sites](Transpose/Scalar/Sites.lean). [`Transpose.Robin.Mid.arithmetic_0`](Transpose/Scalar/Windows.lean) through [`Transpose.Robin.Mid.arithmetic_10`](Transpose/Scalar/Windows.lean) check all eleven windows. |
| $7/100\le u<1/2$ | [`Transpose.Robin.large`](Transpose/Scalar/Large.lean) uses [`Transpose.Robin.Large.Box.locate`](Transpose/Scalar/Locate.lean) to place the probe. [`Transpose.Robin.Large.P_sharp`](Transpose/Scalar/LargeCoord.lean) and [`Transpose.Robin.Large.Q_simple`](Transpose/Scalar/LargeCoord.lean) bound the two moments (`eqn:sc-P`, `eqn:sc-Q`). [`Transpose.Robin.Large.depth0`](Transpose/Scalar/LargeProbe.lean) and [`Transpose.Robin.Large.depth1`](Transpose/Scalar/LargeProbe.lean) bound the probe depth using the two rows of `eqn:regime-bounds`. [`Transpose.Robin.Large.Box.compare`](Transpose/Scalar/Depth.lean) combines the two ranges split at $a=31/50$. |

[`Transpose.Robin.win`](Transpose/Scalar/Interval.lean) writes an interval point as $(l+ht)/(1+t)$ with $t\ge0$. Enlarging the upper endpoint by a small exact rational includes the original right edge. The proofs split the boxes, eliminate impossible branches by inequalities, clear positive denominators, normalize the polynomials and check their signs. [`Transpose.Robin.Large.Box.margin0`](Transpose/Scalar/Margin0.lean), [`Transpose.Robin.Large.Box.margin1`](Transpose/Scalar/Margin1.lean), [`Transpose.Robin.Large.Box.tilt0`](Transpose/Scalar/Tilt0.lean) and [`Transpose.Robin.Large.Box.tilt1`](Transpose/Scalar/Tilt1.lean) cover the boundary $ar=3/10$ directly. [`Transpose.Robin.Large.Box.affine`](Transpose/Scalar/Depth.lean) then gives the bound throughout the allowed range of the perturbation.

#### From almost everywhere to every point

[`Transpose.Robin.Bridge.W_uniform`](Transpose/Comparison/UniformGap.lean) gives the supremum-norm Lipschitz constant $5/2$ independently of $N$ (`eqn:Wlip`). Average over a cube of side $\delta=\theta^2/64$ (`eqn:cube`). [`Transpose.Paper.averaged_error`](Transpose/Comparison/Gap.lean) and [`Transpose.Paper.tied_error`](Transpose/Comparison/Gap.lean) control the error, including coincident coordinates. [`Transpose.Paper.score`](Transpose/Comparison/Drift.lean) and [`Transpose.Paper.response`](Transpose/Comparison/Drift.lean) define the smoothed score and its coordinate response (`eqn:smoothed-score`). The common drift $\sigma=\theta^2/10$ covers the error since $6\delta\le\sigma$. [`Transpose.Paper.score_price`](Transpose/Comparison/Drift.lean), [`Transpose.Paper.score_cross`](Transpose/Comparison/Smooth.lean), [`Transpose.Paper.response_change`](Transpose/Comparison/Drift.lean), [`Transpose.Paper.score_drop`](Transpose/Comparison/Drift.lean) and [`Transpose.Paper.score_partial`](Transpose/Comparison/Drift.lean) give the bounds and the partial derivatives. [`Transpose.Paper.faceScale_bound`](Transpose/Comparison/Drift.lean) yields $2/\delta=128/\theta^2$.

#### Discrete lower bounds

Let $q$ be **any** feasible count and $X\ge100$. The case $q>dX$ follows immediately in [`Transpose.Lower.Large.reset_of_comparison`](Transpose/Lower/Reset.lean) and [`Transpose.Lower.Large.free_of_comparison`](Transpose/Lower/Environment.lean). Otherwise use $\theta=1/X$, $e=1/X^2$ and $L=8192X^4$ (`eqn:globals`). [`Transpose.Lower.Large.budget_eq`](Transpose/Lower/Parameters.lean) and [`Transpose.Lower.Large.log_power`](Transpose/Lower/Parameters.lean) establish $64D_N=eL$ and $X^{17}\le d$ (`eqn:globalbudget`).

* **Reset.** [`Transpose.Lower.Large.reset_width`](Transpose/Lower/Reset.lean) bounds the width of the terminal rectangle. [`Transpose.Lower.Large.reset_cube_grow`](Transpose/Lower/Reset.lean) controls coordinate changes (`eqn:resetpos`). [`Transpose.Lower.Large.reset_step`](Transpose/Lower/Reset.lean) applies the comparison at the rectangle and [`Transpose.Lower.reset`](Transpose/Lower/Bounds.lean) gives `eqn:resetlower`.
* **Channel.** Put $M=d/X$, $R=d/X^3$. [`Transpose.Cells.LowFree.count`](Transpose/Lower/Free/Count.lean) takes the ceiling of $(q+d)/(d-M)$, and [`Transpose.Cells.LowFree.clipped`](Transpose/Lower/Free/Count.lean) handles every column beyond this cutoff. [`Transpose.Lower.position`](Transpose/Lower/Clipped.lean) and [`Transpose.Lower.adjusted`](Transpose/Lower/Potential.lean) implement the clipped coordinates and the correction involving $-X\lvert h\rvert/d$ (`eqn:cap`, `eqn:freer`, `eqn:freeV`). [`Transpose.Lower.Large.free_width`](Transpose/Lower/Endpoint.lean) bounds the number of stored coordinates. [`Transpose.Lower.Large.position_cube_grow`](Transpose/Lower/Endpoint.lean), [`Transpose.Lower.Large.gap_identity`](Transpose/Lower/Clipped.lean), [`Transpose.Lower.Large.step_free`](Transpose/Lower/Step.lean) and [`Transpose.Lower.Large.dual`](Transpose/Lower/Dual.lean) handle single moves, including coincident clipped positions (`eqn:mobius`, `eqn:realpair`, `eqn:stepfree`). Comparing weights in dimensions $d$ and $d+1$ gives [`Transpose.Cells.prob_recip`](Transpose/Cells/EvaluateEndpoint.lean) and [`Transpose.Cells.prob_log_cap`](Transpose/Cells/EvaluateEndpoint.lean), applied in [`Transpose.Cells.LowFree.endpoint`](Transpose/Lower/Free/Endpoint.lean) (`eqn:terminalcap`). [`Transpose.Lower.Large.free_step`](Transpose/Lower/Environment.lean) and [`Transpose.Lower.free`](Transpose/Lower/Bounds.lean) yield `eqn:freelower` without a width assumption on the circuit.


<details>
<summary>More equation references for Appendices B and C</summary>

These links locate the intermediate calculations used in the proof. Several manuscript equations are combined in a single estimate. The links indicate where to inspect that step.

| TeX labels | Calculation |
| --- | --- |
| `eqn:vacancy-odds` | [`Transpose.Pulse.odds`](Transpose/Pulse/Grid.lean), [`Transpose.Pulse.mass`](Transpose/Pulse/Prefix.lean) and [`Transpose.Pulse.moment`](Transpose/Pulse/Prefix.lean) define the odds, prefix mass and first moment. [`Transpose.Sweep.odds_step`](Transpose/Pulse/Sweep/Boundary.lean) gives the increment. |
| `eqn:slope`, `eqn:pulseover` | [`Transpose.Sweep.slopes`](Transpose/Pulse/Sweep/Boundary.lean), [`Transpose.Sweep.out_sq`](Transpose/Pulse/Sweep/Boundary.lean) and the recurrence [`Transpose.Pulse.Shape.Prec`](Transpose/Pulse/Window.lean) |
| `eqn:block-amplitudes`, `eqn:geometric-parameters` | [`Transpose.Pulse.Shape.P`](Transpose/Pulse/Window.lean), [`Transpose.Pulse.Shape.B`](Transpose/Pulse/Window.lean) and [`Transpose.Pulse.Shape.A`](Transpose/Pulse/Window.lean) define the recurrence. [`Transpose.Pulse.window`](Transpose/Pulse/Basic.lean) and [`Transpose.Pulse.factor`](Transpose/Pulse/Basic.lean) use a fixed ratio. |
| `eqn:factor1`, `eqn:factor2`, `eqn:momentcoeff` | Window factorization [`Transpose.Pulse.window_factor`](Transpose/Pulse/Basic.lean), [`Transpose.Pulse.factor_identity`](Transpose/Pulse/Basic.lean) and the rounded coefficients [`Transpose.Pulse.Mesh.coeff_left`](Transpose/Pulse/Mesh.lean), [`Transpose.Pulse.Mesh.coeff_right`](Transpose/Pulse/Mesh.lean) |
| `eqn:rounded-grid`, `eqn:pulse-entrance` | [`Transpose.Pulse.Shape.K`](Transpose/Pulse/Grid.lean) and [`Transpose.Pulse.Mesh.a`](Transpose/Pulse/Mesh.lean) give the scale and integer knots. [`Transpose.Pulse.Mesh.raw`](Transpose/Pulse/Input.lean) gives the unnormalized entrance. |
| `eqn:elementary-array`, `eqn:correction-pair` | [`Transpose.Freeze.Atom.H`](Transpose/Freeze/Atom.lean) and [`Transpose.Freeze.Atom.V`](Transpose/Freeze/Atom.lean) define the ideal array. [`Transpose.Freeze.extraJ`](Transpose/Freeze/Array.lean) and [`Transpose.Freeze.extraK`](Transpose/Freeze/Array.lean) give the two corrections. |
| `eqn:old-increment`, `eqn:shortideal`, `eqn:products`, `eqn:reserve` | [`Transpose.Freeze.Sweep`](Transpose/Freeze/Array.lean), [`Transpose.Freeze.History.old_weight`](Transpose/Freeze/Weight.lean), [`Transpose.Freeze.History.old_down`](Transpose/Freeze/History.lean), [`Transpose.Freeze.History.old_across`](Transpose/Freeze/History.lean), [`Transpose.Freeze.History.reserve`](Transpose/Freeze/History.lean) |
| `eqn:entrance-law`, `eqn:carry-mass` | [`Transpose.Freeze.Sweep.entry`](Transpose/Freeze/Stage.lean) and [`Transpose.Freeze.Sweep.Stage.inlet_cut`](Transpose/Freeze/Stage.lean) describe the input. [`Transpose.Freeze.Sweep.backlog`](Transpose/Freeze/Carry.lean), [`Transpose.Freeze.release`](Transpose/Freeze/Exit.lean) and [`Transpose.Freeze.Sweep.carry`](Transpose/Freeze/Carry.lean) account for the outgoing mass. |
| `eqn:shortbudget`, `eqn:carrysplit`, `eqn:joindecay` | [`Transpose.Freeze.Sweep.Stage.defect`](Transpose/Freeze/Stage.lean), [`Transpose.Freeze.carry_split`](Transpose/Freeze/Exit.lean), [`Transpose.Freeze.meets_early`](Transpose/Freeze/Join.lean), [`Transpose.Freeze.meets_late`](Transpose/Freeze/Join.lean) |
| `eqn:logistic-step`, `eqn:level-function` | [`Transpose.Robin.Sig.p_has`](Transpose/Comparison/Robin/Sig.lean) identifies the derivative of the logistic step. [`Transpose.Robin.Fit.Hills.CDF`](Transpose/Comparison/Robin/CDF.lean) takes the upper branch at equality. |
| `eqn:gammas`, `eqn:packet`, `eqn:split`, `eqn:area` | [`Transpose.Robin.Fit.Hills.telescope`](Transpose/Comparison/Robin/Records.lean), [`Transpose.Robin.Fit.Hills.packet_value`](Transpose/Comparison/Robin/Records.lean), [`Transpose.Robin.Fit.Hills.U_split`](Transpose/Comparison/Robin/CDF.lean), [`Transpose.Robin.Fit.Hills.upper_val`](Transpose/Comparison/Robin/Level.lean) |
| `eqn:ws`, `eqn:fitderiv`, `eqn:fit-bounds` | [`Transpose.Robin.Fit.Hills.w_bound`](Transpose/Comparison/Robin/CDF.lean), [`Transpose.Robin.Fit.Hills.pay_deriv`](Transpose/Comparison/Robin/PayFamily.lean), [`Transpose.Robin.Fit.Hills.H_bounds`](Transpose/Comparison/Robin/Lipschitz.lean) |
| `eqn:gdef`, `eqn:g-id` | [`Transpose.Robin.Sig.g`](Transpose/Comparison/Robin/Sig.lean), [`Transpose.Robin.Sig.p_gap`](Transpose/Comparison/Robin/SigPair.lean), [`Transpose.Robin.Sig.q_pair`](Transpose/Comparison/Robin/SigPair.lean), [`Transpose.Robin.Sig.g_has`](Transpose/Comparison/Robin/SigDeriv.lean) |
| `eqn:forced`, `eqn:sources`, `eqn:difference` | [`Transpose.Robin.Fit.Hills.load`](Transpose/Comparison/Robin/Sources.lean), [`Transpose.Robin.Fit.Hills.decomposition`](Transpose/Comparison/Robin/Sources.lean), [`Transpose.Robin.Fit.Hills.gain_diff`](Transpose/Comparison/Robin/Sources.lean), [`Transpose.Robin.Fit.Hills.H_change`](Transpose/Comparison/Robin/Delta.lean) |
| `eqn:tent`, `eqn:sandwich` | [`Transpose.Robin.Fit.tent`](Transpose/Comparison/Robin/Tent.lean), [`Transpose.Robin.Sig.adequate`](Transpose/Comparison/Robin/SigTent.lean) |
| `eqn:lower-rate`, `eqn:boundsCD` | [`Transpose.Weak.inc`](Transpose/Comparison/Weak/Integral.lean), [`Transpose.Robin.Bridge.speed`](Transpose/Comparison/Weak/BridgeRate.lean), [`Transpose.Robin.Bridge.pay_bound`](Transpose/Comparison/Weak/BridgeValue.lean) |
| `eqn:Jdef`, `eqn:primitives`, `eqn:derivativeA`, `eqn:paid` | [`Transpose.Robin.Sig.J`](Transpose/Comparison/Robin/Sig.lean), [`Transpose.Robin.Sig.T_has`](Transpose/Comparison/Robin/SigDeriv.lean), [`Transpose.Robin.Sig.J_has`](Transpose/Comparison/Robin/SigDeriv.lean), [`Transpose.Robin.Pay.top_has`](Transpose/Comparison/Robin/PayArc.lean), [`Transpose.Robin.Pay.bot_has`](Transpose/Comparison/Robin/PayArc.lean), [`Transpose.Robin.Pay.witnesses`](Transpose/Comparison/Robin/PayTotal.lean) |
| `eqn:slope-cancellation` | [`Transpose.Robin.Pay.residual_id`](Transpose/Comparison/Robin/PayPoint.lean) and [`Transpose.Robin.Pay.residual_le`](Transpose/Comparison/Robin/PayPoint.lean) give the cancellation and the pointwise bound. |
| `eqn:scaled-variables`, `eqn:area-variables` | [`Transpose.Robin.A`](Transpose/Scalar/Data.lean), [`Transpose.Robin.B`](Transpose/Scalar/Data.lean), [`Transpose.Robin.L`](Transpose/Scalar/Data.lean), [`Transpose.Robin.Mean.R`](Transpose/Comparison/Robin/Mean.lean), [`Transpose.Robin.Sig.area`](Transpose/Comparison/Robin/SigIntegral.lean) and [`Transpose.Robin.Mean.massLB`](Transpose/Comparison/Robin/Mean.lean) |
| `eqn:sc-axis`, `eqn:sc-mass`, `eqn:sc-area` | [`Transpose.Robin.Sig.axis_eq`](Transpose/Comparison/Robin/SigPair.lean), [`Transpose.Robin.Sig.mass_eq`](Transpose/Comparison/Robin/SigIntegral.lean), [`Transpose.Robin.Sig.area_ge`](Transpose/Comparison/Robin/SigIntegral.lean), [`Transpose.Robin.Sig.area_slope`](Transpose/Comparison/Robin/SigIntegral.lean) |
| `eqn:scaled-deficit`, `eqn:cost-identity` | [`Transpose.Robin.Mean.bracket`](Transpose/Comparison/Robin/Mean.lean) and [`Transpose.Robin.Mean.cost`](Transpose/Comparison/Robin/Mean.lean) define the two quantities. [`Transpose.Robin.Sig.charge_eq`](Transpose/Comparison/Robin/SigCost.lean) proves the identity after clearing the denominator. |
| `eqn:sc-coarse`, `eqn:sc-target`, `eqn:sc-cost` | [`Transpose.Robin.Sig.cost_nonpos`](Transpose/Comparison/Robin/SigCost.lean), [`Transpose.Robin.T`](Transpose/Scalar/Data.lean), [`Transpose.Robin.κ`](Transpose/Scalar/Data.lean), [`Transpose.Robin.Sig.on_loss`](Transpose/Comparison/Robin/SigCost.lean), [`Transpose.Robin.Sig.toData`](Transpose/Comparison/Robin/SigData.lean) |
| `eqn:test-functions` | [`Transpose.Robin.X`](Transpose/Scalar/Data.lean), [`Transpose.Robin.k`](Transpose/Scalar/Data.lean), [`Transpose.Robin.F`](Transpose/Scalar/Data.lean) and [`Transpose.Robin.D`](Transpose/Scalar/Data.lean) define the scalar functions. [`Transpose.Robin.Sig.depth_eq`](Transpose/Comparison/Robin/SigData.lean) relates the depth to the profile. |
| `eqn:window-coefficients`, `eqn:square-completion` | [`Transpose.Robin.Mid.Xc`](Transpose/Scalar/Dual.lean), [`Transpose.Robin.Mid.Yc`](Transpose/Scalar/Dual.lean) and [`Transpose.Robin.Mid.Zc`](Transpose/Scalar/Dual.lean) define the coefficients. The proof of [`Transpose.Robin.Mid.kernel_aux`](Transpose/Scalar/Dual.lean) completes the square. |
| `eqn:window-bounds` | [`Transpose.Robin.Mid.gain`](Transpose/Scalar/MidBase.lean) and [`Transpose.Robin.Mid.loss`](Transpose/Scalar/MidBase.lean) are the functions $G$ and $H$. |
| `eqn:rescaled-ratio`, `eqn:rational-envelope` | [`Transpose.Robin.Large.Box.credit_eq`](Transpose/Scalar/Locate.lean) and [`Transpose.Robin.Large.Box.cost_eq`](Transpose/Scalar/Locate.lean) give the rescaled expressions. [`Transpose.Robin.Large.f_cap`](Transpose/Scalar/LargeAtanh.lean), [`Transpose.Robin.Large.f_rough`](Transpose/Scalar/LargeAtanh.lean) and [`Transpose.Robin.Large.cap_probe`](Transpose/Scalar/LargeAtanh.lean) give the rational bounds. |
| `eqn:regime-bounds` | [`Transpose.Robin.Large.support_exact`](Transpose/Scalar/LargeProbe.lean) is the coefficient identity used for the second row. [`Transpose.Robin.Large.lower1`](Transpose/Scalar/LargeProbe.lean) proves the corresponding lower bound. |
| `eqn:weight-comparison` | [`Transpose.LowReset.gap_sq`](Transpose/Lower/Reset/Gap.lean), [`Transpose.LowReset.pos_distance`](Transpose/Lower/Reset/SmoothPos.lean) and [`Transpose.LowReset.weight_ratio`](Transpose/Lower/Reset/Gap.lean) cover the reset coordinates. |
| `eqn:capped-weights` | [`Transpose.Lower.Large.gap_bound`](Transpose/Lower/Clipped.lean), [`Transpose.Lower.Large.position_gap`](Transpose/Lower/Step.lean) and [`Transpose.Lower.Large.velocity_ratio`](Transpose/Lower/Clipped.lean) cover the clipped coordinates. |
| `eqn:margins`, `eqn:changes` | [`Transpose.Lower.Large.rounded`](Transpose/Lower/Dual.lean), [`Transpose.Lower.Large.derivative_change`](Transpose/Lower/Dual.lean), [`Transpose.Cells.LowFree.Round.pair`](Transpose/Lower/Free/SmoothRound.lean) |

</details>

### Independent results outside Theorem 1

Appendices D–F address questions outside the Lean formalization of Theorem 1.

| Appendix | Independent questions |
| --- | --- |
| D | 20 `cor:choice` coherent control of direction, 21 `prop:width` minimum total cost with early delivery, 22 `prop:times` joint delivery and reset times, 23 `prop:sparse` constructions with fewer frozen columns |
| E | Small-dimension schedules, parallel benchmarks and the finite reset certificates [checked in Python](#reproducing-the-checks-in-appendices-c-and-e) |
| F | 24 `prop:common` delivery, reset and coherent choice for other transformations, 25 `prop:local` local second-order simulation |
