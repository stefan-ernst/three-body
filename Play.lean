module

import ThreeBody.BinaryClearance
import ThreeBody.LunarGrid
import ThreeBody.BitBlocks
import ThreeBody.BlockStart
import ThreeBody.BlockReplay
import ThreeBody.BlockComplete
import ThreeBody.BoxSchedule
import ThreeBody.BoxTransform
import ThreeBody.BoxDomain
import ThreeBody.CappedDate
import ThreeBody.CellScalePhysical
import ThreeBody.CellObstruction
import ThreeBody.FormatGrid
import ThreeBody.CellScaleCost
import ThreeBody.CellScaleMixed
import ThreeBody.CellVariation
import ThreeBody.ChainCertificate
import ThreeBody.ChainMesh
import ThreeBody.ChartPromise
import ThreeBody.ClippedDomain
import ThreeBody.ClusterWindow
import ThreeBody.ClockPole
import ThreeBody.Examples.Collinear
import ThreeBody.CouplingImpulse
import ThreeBody.DateMetric
import ThreeBody.DeformReadout
import ThreeBody.DistanceCertificate
import ThreeBody.EndpointCell
import ThreeBody.EndpointSign
import ThreeBody.EndpointTurn
import ThreeBody.OrderExchange
import ThreeBody.RelativeLength
import ThreeBody.PerimeterClock
import ThreeBody.TurnBudget
import ThreeBody.MeanTransfer
import ThreeBody.GermGrid
import ThreeBody.PrefixStrip
import ThreeBody.DigitalTrace
import ThreeBody.DigitPeriod
import ThreeBody.WordCarry
import ThreeBody.ColumnSign
import ThreeBody.MomentDual
import ThreeBody.ClockMinor
import ThreeBody.EndpointArea
import ThreeBody.EndpointCompile
import ThreeBody.EndpointStencil
import ThreeBody.EndpointBuffer
import ThreeBody.EndpointChart
import ThreeBody.EndpointConstraint
import ThreeBody.EndpointIndex
import ThreeBody.EndpointRelation
import ThreeBody.EndpointAlgebraic
import ThreeBody.EndpointDomain
import ThreeBody.EndpointLocal
import ThreeBody.EndpointLabels
import ThreeBody.EndpointTrials
import ThreeBody.EndpointMonomials
import ThreeBody.EndpointRecordLog
import ThreeBody.EndpointRequestSearch
import ThreeBody.EndpointSignSearch
import ThreeBody.EndpointSignCost
import ThreeBody.EndpointSignParameters
import ThreeBody.EndpointMeshTime
import ThreeBody.EndpointDistanceGap
import ThreeBody.EndpointShortest
import ThreeBody.EndpointOneTime
import ThreeBody.EndpointRobustSize
import ThreeBody.EndpointBufferPeak
import ThreeBody.EndpointPatternCount
import ThreeBody.EndpointHullLocal
import ThreeBody.EndpointSwitch
import ThreeBody.EndpointRelative
import ThreeBody.EndpointRestrictedScan
import ThreeBody.EndpointEllipse
import ThreeBody.BlockLaunchCost
import ThreeBody.EndpointProbe
import ThreeBody.EndpointLeaf
import ThreeBody.EndpointPeak
import ThreeBody.EndpointLadder
import ThreeBody.EndpointGuard
import ThreeBody.EndpointAtlas
import ThreeBody.EndpointTableSize
import ThreeBody.EndpointMachine
import ThreeBody.EndpointSearch
import ThreeBody.EndpointCompression
import ThreeBody.EscapeCertificate
import ThreeBody.EscapeLog
import ThreeBody.EscapePrediction
import ThreeBody.FixedTape
import ThreeBody.FlightCertificate
import ThreeBody.Examples.FlybyExample
import ThreeBody.IntervalReset
import ThreeBody.JetUniform
import ThreeBody.Koopman
import ThreeBody.LaunchRows
import ThreeBody.LaunchVariation
import ThreeBody.LogClock
import ThreeBody.ParabolicSection
import ThreeBody.CaptureTrace
import ThreeBody.ParityBlock
import ThreeBody.Examples.PhaseExample
import ThreeBody.PinnedTorus
import ThreeBody.PlanetaryBlocks
import ThreeBody.EightSuspension
import ThreeBody.EightTilt
import ThreeBody.Prediction
import ThreeBody.PredictionIntrinsic
import ThreeBody.PredictionFeatures
import ThreeBody.PrefixInverse
import ThreeBody.PowerLogDFT
import ThreeBody.PowerCertificate
import ThreeBody.Recenter
import ThreeBody.RestartTube
import ThreeBody.ReturnBoxes
import ThreeBody.ReturnMesh
import ThreeBody.ReturnPower
import ThreeBody.ReturnShear
import ThreeBody.ReturnTarget
import ThreeBody.ReturnChain
import ThreeBody.ReturnConnection
import ThreeBody.ReturnPromise
import ThreeBody.ReturnSampling
import ThreeBody.ReturnRigidity
import ThreeBody.ReturnFlight
import ThreeBody.ReturnPredict
import ThreeBody.ReturnPairings
import ThreeBody.ReturnReal
import ThreeBody.ReturnCancellation
import ThreeBody.ReturnColumns
import ThreeBody.ReturnNoPaths
import ThreeBody.ReturnSource
import ThreeBody.VirialClock
import ThreeBody.ReturnSpin
import ThreeBody.ReturnAddress
import ThreeBody.ReturnPhaseLoss
import ThreeBody.ReturnVolume
import ThreeBody.ReturnPrefix
meta import ThreeBody.ReturnPrefix
import ThreeBody.ReturnSign
import ThreeBody.ReturnStrip
import ThreeBody.ReturnTrace
import ThreeBody.Scatter
import ThreeBody.ShapeBlocks
import ThreeBody.ShapeDrift
import ThreeBody.SharedCurves
import ThreeBody.FrequencyPairs
import ThreeBody.PairedCurves
import ThreeBody.MatchedRates
import ThreeBody.RowLabel
import ThreeBody.ShortLabel
import ThreeBody.RateRefinement
import ThreeBody.CellSpectrum
import ThreeBody.PointResponse
import ThreeBody.PointGrid
import ThreeBody.LagBand
import ThreeBody.CorrectionWeight
import ThreeBody.PhaseAmplitude
import ThreeBody.TimeShiftGrid
import ThreeBody.StripGrid
import ThreeBody.Lambert
import ThreeBody.Synchronized
import ThreeBody.ScalarJet
import ThreeBody.ScalarSamples
import ThreeBody.ImplicitGate
import ThreeBody.ReturnIdentity
import ThreeBody.ScalarGate
import ThreeBody.PlanetaryReturn
import ThreeBody.SliceBlocks
import ThreeBody.SourceMoments
import ThreeBody.SpatialBoundary
import ThreeBody.SpatialCertificate
import ThreeBody.SquareRoots
import ThreeBody.Survivor
import ThreeBody.TidalClock
import ThreeBody.BinaryMoment
import ThreeBody.ReturningClock
import ThreeBody.SecularClock
import ThreeBody.LockedClock
import ThreeBody.KickWindow
import ThreeBody.KickDrift
import ThreeBody.KickSpectrum
import ThreeBody.TriangleSpectrum
import ThreeBody.ResonanceLayer
import ThreeBody.SexticExchange
import ThreeBody.SaddleBand
import ThreeBody.SaddleEnds
import ThreeBody.MassSplit
import ThreeBody.KickClock
import ThreeBody.SplitClock
import ThreeBody.TorusBlocks
import ThreeBody.TurnIndex
import ThreeBody.UniformError
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open ThreeBody

#print axioms TidalClock.phase
#print axioms BinaryMoment.fast
#print axioms BinaryMoment.drift
#print axioms BinaryMoment.mean
#print axioms BinaryMoment.holder
#print axioms ReturningClock.modes
#print axioms ReturningClock.spin
#print axioms ReturningClock.radial
#print axioms ReturningClock.phase
#print axioms SecularClock.action
#print axioms SecularClock.recoil
#print axioms SecularClock.nonradial
#print axioms LockedClock.pair
#print axioms LockedClock.disk
#print axioms KickWindow.conserved
#print axioms KickWindow.shell
#print axioms KickWindow.clock
#print axioms KickWindow.modes
#print axioms KickWindow.squares
#print axioms KickWindow.section_jet
#print axioms KickWindow.fit
#print axioms KickWindow.join
#print axioms KickDrift.twist
#print axioms KickDrift.iterate
#print axioms KickDrift.trap
#print axioms KickDrift.frozen
#print axioms KickDrift.virial
#print axioms KickDrift.near_axis
#print axioms KickDrift.angle
#print axioms KickDrift.gap
#print axioms KickDrift.local_gap
#print axioms KickDrift.miss
#print axioms KickDrift.degree
#print axioms KickSpectrum.forces
#print axioms KickSpectrum.divisor
#print axioms KickSpectrum.shifted
#print axioms KickSpectrum.jet_budget
#print axioms KickSpectrum.nilpotent
#print axioms KickSpectrum.transport
#print axioms KickSpectrum.adjoint
#print axioms KickSpectrum.clock
#print axioms TriangleSpectrum.conic
#print axioms TriangleSpectrum.exchange
#print axioms TriangleSpectrum.projection
#print axioms TriangleSpectrum.fast
#print axioms TriangleSpectrum.moved
#print axioms TriangleSpectrum.slow
#print axioms TriangleSpectrum.hj
#print axioms ResonanceLayer.sidebands
#print axioms ResonanceLayer.signs
#print axioms ResonanceLayer.interior
#print axioms ResonanceLayer.lifted
#print axioms ResonanceLayer.layer
#print axioms ResonanceLayer.margin
#print axioms ResonanceLayer.budget
#print axioms ResonanceLayer.shear
#print axioms SexticExchange.residue
#print axioms SexticExchange.gauge
#print axioms SexticExchange.survives
#print axioms SexticExchange.doubling
#print axioms SexticExchange.adjoint
#print axioms SaddleBand.flag
#print axioms SaddleBand.drift
#print axioms SaddleBand.passage
#print axioms SaddleBand.collar
#print axioms SaddleBand.charge
#print axioms SaddleEnds.secant
#print axioms SaddleEnds.invert
#print axioms SaddleEnds.ambiguous
#print axioms SaddleEnds.face
#print axioms SaddleEnds.subdate
#print axioms MassSplit.clear
#print axioms MassSplit.common
#print axioms MassSplit.restricted
#print axioms MassSplit.simultaneous
#print axioms Kick.forced_law
#print axioms Kick.normalize
#print axioms Kick.azimuth
#print axioms Kick.freeze
#print axioms Kick.clocks
#print axioms Kick.join
#print axioms Split.quadratic
#print axioms Split.cubic
#print axioms Split.partition
#print axioms Split.drift
#print axioms Split.predict
#print axioms Split.longitude
#print axioms Split.raw
#print axioms Split.separate
#print axioms Split.join

#print axioms PredictionTarget.wide_node_fraction
#print axioms PredictionTarget.Lunar.machine
#print axioms EndpointCell.reciprocal
#print axioms EndpointCell.unshear
#print axioms EndpointCell.inverse_gain
#print axioms EndpointCell.right_solve
#print axioms EndpointCell.Near.inverse
#print axioms EndpointCell.Near.residual
#print axioms EndpointCell.realizes
#print axioms EndpointChart.select
#print axioms EndpointChart.relative
#print axioms EndpointChart.slope
#print axioms EndpointChart.occupation
#print axioms EndpointChart.energy
#print axioms EndpointChart.readout
#print axioms EndpointIndex.matching
#print axioms EndpointIndex.extend
#print axioms EndpointIndex.gap
#print axioms EndpointIndex.sheet
#print axioms EndpointIndex.atlas
#print axioms EndpointIndex.grid
#print axioms EndpointRelation.Safety.exact
#print axioms EndpointRelation.Safety.confined
#print axioms EndpointRelation.Pass.short
#print axioms EndpointRelation.Pass.cover
#print axioms EndpointRelation.Pass.endpoint
#print axioms EndpointRelation.sound
#print axioms EndpointRelation.join
#print axioms EndpointRelation.slack
#print axioms EndpointRelation.spread
#print axioms EndpointRelation.switches
#print axioms EndpointDomain.Pass.cell
#print axioms EndpointDomain.Pass.prefix
#print axioms EndpointDomain.sound
#print axioms EndpointDomain.dictionary
#print axioms EndpointDomain.enclosure
#print axioms EndpointDomain.power_guard
#print axioms EndpointDomain.pilot
#print axioms EndpointDomain.compose
#print axioms EndpointDomain.descend
#print axioms EndpointForms.relation_iff
#print axioms EndpointDiscovery.Margins.accept
#print axioms EndpointDiscovery.Margins.singleton
#print axioms EndpointDiscovery.local_pass
#print axioms EndpointDiscovery.Patch.finish
#print axioms EndpointDiscovery.Patch.accuracy
#print axioms EndpointDiscovery.Patch.enclosed
#print axioms EndpointDiscovery.Learner.label
#print axioms EndpointDiscovery.Recipe.discover
#print axioms EndpointDiscovery.Taylor.accurate
#print axioms EndpointDiscovery.Features.selects
#print axioms EndpointDiscovery.Grid.Promise.construct
#print axioms EndpointDiscovery.Grid.Promise.physical
#print axioms EndpointDiscovery.Mesh.first
#print axioms EndpointDiscovery.Grid.questions
#print axioms EndpointDiscovery.Mesh.scan_queries
#print axioms EndpointDiscovery.Mesh.success
#print axioms EndpointDiscovery.Monomials.regular
#print axioms EndpointDiscovery.Monomials.represent
#print axioms EndpointDiscovery.Storage.table
#print axioms EndpointDiscovery.Storage.polynomial
#print axioms EndpointDiscovery.Mesh.history_bits
#print axioms EndpointDiscovery.Mesh.history_queries
#print axioms EndpointDiscovery.Mesh.capped_success
#print axioms EndpointDiscovery.Request.compile
#print axioms EndpointDiscovery.Request.same
#print axioms EndpointDiscovery.Request.Paid.transcript
#print axioms EndpointDiscovery.Request.uniform
#print axioms EndpointDiscovery.Request.sound
#print axioms EndpointDiscovery.Request.success
#print axioms EndpointDiscovery.Request.domain_iff
#print axioms EndpointDiscovery.Signs.clear_size
#print axioms EndpointDiscovery.Signs.atom_size
#print axioms EndpointDiscovery.Signs.question_iff
#print axioms EndpointDiscovery.Signs.violation_iff
#print axioms EndpointDiscovery.Signs.domain_iff
#print axioms EndpointDiscovery.Signs.exists_iff
#print axioms EndpointDiscovery.Signs.transcript
#print axioms EndpointDiscovery.Signs.series_grid
#print axioms EndpointDiscovery.Signs.series_short
#print axioms EndpointDiscovery.Signs.expansion
#print axioms EndpointDiscovery.Signs.rates
#print axioms EndpointDiscovery.Signs.communication
#print axioms EndpointDiscovery.Signs.uniform
#print axioms EndpointDiscovery.Signs.parameters
#print axioms EndpointDiscovery.Signs.semantic_oracle
#print axioms EndpointDiscovery.Mesh.delay
#print axioms EndpointDiscovery.Mesh.linear
#print axioms EndpointDiscovery.Mesh.exponential
#print axioms EndpointDiscovery.Mesh.obstruction
#print axioms EndpointDiscovery.Mesh.time
#print axioms EndpointDiscovery.Mesh.slow
#print axioms EndpointDiscovery.distance_gap
#print axioms EndpointDiscovery.ShortStage.pass
#print axioms EndpointDiscovery.ShortStage.accepted
#print axioms EndpointDiscovery.ShortStage.linear
#print axioms EndpointDiscovery.shortest_spec
#print axioms EndpointDiscovery.ShortStage.separation_cost
#print axioms EndpointDiscovery.Fifth.enclose
#print axioms EndpointPolynomial.sharp
#print axioms EndpointDiscovery.OneStage.fits_iff
#print axioms EndpointDiscovery.OneStage.first_cell
#print axioms EndpointDiscovery.OneStage.success
#print axioms EndpointDiscovery.OneStage.verified
#print axioms EndpointDiscovery.RationalRows.compute
#print axioms EndpointDiscovery.OneStage.Clock.reply_eq
#print axioms EndpointDiscovery.OneStage.Clock.resources
#print axioms CellLie.Small.quarter
#print axioms EndpointDomain.Pass.robust
#print axioms EndpointDomain.Robust.raise
#print axioms EndpointDomain.Pass.middle_ball
#print axioms EndpointDomain.Pass.disturbed
#print axioms EndpointDiscovery.robust_size
#print axioms EndpointDiscovery.Switch.obstruction
#print axioms EndpointDiscovery.Switch.superpolynomial
#print axioms EndpointDiscovery.Equations.uniform
#print axioms EndpointDiscovery.Equations.all_dates
#print axioms EndpointDiscovery.Equations.complete
#print axioms EndpointDiscovery.Restricted.strengthen
#print axioms EndpointDiscovery.Restricted.mask_size
#print axioms EndpointDiscovery.Restricted.first_acceptance
#print axioms EndpointDiscovery.Restricted.baseline
#print axioms EndpointDiscovery.JetSeeds.sound
#print axioms EndpointDiscovery.JetSeeds.kernel
#print axioms EndpointDiscovery.JetSeeds.equivalent
#print axioms EndpointDiscovery.Restricted.from_prefixes
#print axioms EndpointDiscovery.Patterns.complete
#print axioms EndpointDiscovery.Rounding.recover_ok
#print axioms EndpointDiscovery.Patterns.success
#print axioms EndpointDiscovery.Patterns.sound
#print axioms EndpointDiscovery.Patterns.solve_cost
#print axioms EndpointDiscovery.Patterns.Reads.transcript
#print axioms EndpointDiscovery.Patterns.enlarge
#print axioms EndpointDiscovery.Patterns.search_success
#print axioms EndpointDiscovery.Patterns.recover
#print axioms EndpointDiscovery.Patterns.shortest_cover
#print axioms EndpointDiscovery.Patterns.uniform
#print axioms SignCount.power_bound
#print axioms SignCount.peaks
#print axioms SignCount.weak_bound
#print axioms EndpointDiscovery.Patterns.pattern_bound
#print axioms EndpointDiscovery.Patterns.cover_of_length
#print axioms EndpointDiscovery.Patterns.bounded_recovery
#print axioms EndpointDiscovery.Patterns.cover_of_hit
#print axioms EndpointDiscovery.Patterns.first_acceptance
#print axioms EndpointDiscovery.Hull.locate_spec
#print axioms EndpointDiscovery.Hull.advance
#print axioms EndpointDiscovery.Hull.success
#print axioms EndpointDiscovery.Hull.uniform
#print axioms EndpointDiscovery.Hull.first_acceptance
#print axioms EndpointDiscovery.Hull.attenuate
#print axioms EndpointDiscovery.Hull.witness
#print axioms EndpointDiscovery.Phase.bounds
#print axioms EndpointDiscovery.Phase.Eccentric.recover
#print axioms EndpointDiscovery.Phase.Eccentric.ladder
#print axioms EndpointDiscovery.Phase.Eccentric.residual_readout
#print axioms EndpointDiscovery.Phase.Eccentric.predict
#print axioms EndpointDiscovery.Phase.Eccentric.direct
#print axioms EndpointDiscovery.Buffer.shortest_joint
#print axioms EndpointDiscovery.Buffer.shortest_witness
#print axioms EndpointDiscovery.Hull.Affine.local_margin
#print axioms EndpointDiscovery.noise_floor
#print axioms BlockLearn.Binary.launch_cost
#print axioms EndpointProbe.Pairs.locate
#print axioms EndpointProbe.descend
#print axioms EndpointProbe.field_gain
#print axioms EndpointProbe.partial_gain
#print axioms EndpointProbe.Pairs.throughout
#print axioms EndpointProbe.bootstrap
#print axioms EndpointProbe.frame
#print axioms EndpointConstraint.chord
#print axioms EndpointConstraint.reset
#print axioms EndpointConstraint.double
#print axioms EndpointConstraint.mixed
#print axioms EndpointConstraint.corners
#print axioms EndpointConstraint.rectangle
#print axioms EndpointArea.reach
#print axioms EndpointArea.mixed
#print axioms EndpointArea.paired
#print axioms EndpointArea.tube
#print axioms EndpointDisk.Disk.reset
#print axioms EndpointDisk.Gates.prove
#print axioms EndpointFlight.Pass.blocks
#print axioms EndpointFlight.Pass.prefix
#print axioms EndpointFlight.Pass.flight
#print axioms EndpointReadout.estimate
#print axioms EndpointReadout.sound
#print axioms EndpointTicket.sound
#print axioms EndpointWitness.local_check
#print axioms EndpointCompile.local_ticket
#print axioms EndpointCompile.certified_family
#print axioms EndpointFlight.of_bound
#print axioms EndpointPlane.Fits.hol
#print axioms EndpointPlane.Fits.real
#print axioms EndpointSquare.Plan.tube
#print axioms EndpointSquare.Plan.endpoint
#print axioms EndpointStencil.patch
#print axioms EndpointStencil.sample_bits
#print axioms EndpointStencil.readout
#print axioms EndpointStencil.representation
#print axioms EndpointStencil.exact_domain
#print axioms EndpointStencil.sound
#print axioms EndpointConstraint.tangent
#print axioms EndpointConstraint.symmetric
#print axioms EndpointConstraint.reproduce
#print axioms EndpointConstraint.menu
#print axioms EndpointBuffer.room
#print axioms EndpointBuffer.children
#print axioms EndpointBuffer.sample
#print axioms EndpointBuffer.first_jet
#print axioms EndpointBuffer.reset_ball
#print axioms EndpointBuffer.propagate
#print axioms EndpointLeaf.Pass.on_leaf
#print axioms EndpointLeaf.sound
#print axioms EndpointAlgebraic.pass_iff
#print axioms EndpointAlgebraic.specialize
#print axioms EndpointAlgebraic.leaf_squares
#print axioms EndpointAlgebraic.preserve_squares
#print axioms EndpointAlgebraic.sound
#print axioms EndpointAlgebraic.energy_example
#print axioms EndpointPeak.bump_cost
#print axioms EndpointPeak.bump_value
#print axioms EndpointPeak.localize
#print axioms EndpointPeak.Peak.shift
#print axioms EndpointPeak.Peak.perturb
#print axioms EndpointPeak.half
#print axioms EndpointPeak.witness
#print axioms EndpointPeak.separate
#print axioms EndpointLadder.Control.gain
#print axioms EndpointLadder.Control.double
#print axioms EndpointLadder.ladder
#print axioms EndpointLadder.Control.fit
#print axioms EndpointLadder.Control.thin
#print axioms EndpointLadder.bands
#print axioms EndpointLadder.correct
#print axioms EndpointLadder.projected
#print axioms EndpointLadder.angle_double
#print axioms EndpointLadder.drift_double
#print axioms EndpointGuard.budget
#print axioms EndpointGuard.floor
#print axioms EndpointGuard.snap
#print axioms EndpointGuard.double
#print axioms EndpointGuard.compose
#print axioms EndpointGuard.quotient
#print axioms EndpointGuard.oscillations
#print axioms EndpointAtlas.chord
#print axioms EndpointAtlas.match_step
#print axioms EndpointAtlas.restore
#print axioms EndpointAtlas.transport
#print axioms EndpointAtlas.refine_bound
#print axioms EndpointAtlas.refine
#print axioms EndpointPolynomial.denote_jet
#print axioms EndpointSquare.output
#print axioms EndpointSquare.charge
#print axioms EndpointSquare.Plan.sound
#print axioms EndpointSquare.Plan.complete
#print axioms EndpointSquare.first
#print axioms EndpointSquare.sound
#print axioms EndpointSquare.complete
#print axioms EndpointSquare.exact_domain
#print axioms EndpointSquare.Plan.uniform
#print axioms EndpointPolynomial.reciprocal_length
#print axioms EndpointTensor.recover
#print axioms EndpointTensor.compiled
#print axioms EndpointTensor.serialized
#print axioms EndpointTensor.trial_eq
#print axioms EndpointTensor.sound
#print axioms EndpointTensor.exact_domain
#print axioms EndpointTensor.compressed
#print axioms EndpointTensor.smaller
#print axioms EndpointTensor.representation
#print axioms EndpointTensor.Machine.universal
#print axioms EndpointTensor.Machine.General.domain_iff
#print axioms EndpointTensor.Machine.tensor_only
#print axioms EndpointTensor.Machine.Guarantees.horizons
#print axioms EndpointTensor.Machine.Guarantees.recurrent
#print axioms EndpointTensor.Machine.grid
#print axioms EndpointSquare.representation
#check EndpointCompression.build_length_ge_succ
#print axioms EndpointCompression.build_length_ge_two
#print axioms EndpointCompression.build_length_ge_succ
#check EndpointCompression.cost_length_ge_succ
#print axioms EndpointCompression.cost_length_ge_succ
#check EndpointCompression.circuit_size_ge
#print axioms EndpointCompression.circuit_size_ge
#check EndpointCompression.circuit_size_ge_iterate
#print axioms EndpointCompression.circuit_size_ge_iterate
#check EndpointCompression.guardPol_natDegree_succ
#print axioms EndpointCompression.guardPol_natDegree_succ
#check EndpointCompression.circuit_size_ge_guard
#print axioms EndpointCompression.circuit_size_ge_guard
#check EndpointCompression.affine_circuit_size_five
#print axioms EndpointCompression.affine_circuit_size_five
#check EndpointCompression.iterRat_num_ge
#print axioms EndpointCompression.iterRat_num_ge
#check EndpointCompression.dag_circuit_size_ge_iterate
#print axioms EndpointCompression.dag_circuit_size_ge_iterate
#check EndpointCompression.dag_circuit_size_ge_guard
#print axioms EndpointCompression.dag_circuit_size_ge_guard

#print axioms BitBlocks.contract
#print axioms BitBlocks.pointwise
#print axioms BitBlocks.exchanges
#print axioms BitBlocks.predict
#print axioms BitBlocks.verify

#check BlockCheck.check
#check BlockCheck.sound
#check BlockCheck.accepts
#check BlockCheck.local_acceptance
#check BlockCheck.Collect.replay_eq
#check BlockCheck.reuse_checked
#print axioms BlockArc.continuation
#print axioms BlockArc.sound
#print axioms BlockTrain.Net.contract_eq
#print axioms BlockTrain.Poly.certified
#print axioms BlockColumns.Arrays.residual
#print axioms BlockCheck.check
#print axioms BlockCheck.sound
#print axioms BlockCheck.accepts
#print axioms BlockCheck.local_acceptance
#print axioms BlockCheck.Collect.replay_eq
#print axioms BlockCheck.reuse_checked

#check BlockLearn.Promise
#check BlockLearn.Plan.call_bound
#check BlockLearn.Model.certified
#check BlockLearn.Promise.fit
#print axioms BlockLearn.Table.cramer
#print axioms BlockLearn.Plan.accounting
#print axioms BlockLearn.Plan.call_bound
#print axioms BlockLearn.Model.certified
#print axioms BlockLearn.Promise.fit
#print axioms BlockLearn.Slack.hit
#print axioms BlockLearn.Slack.tube
#print axioms BlockLearn.launch_error
#print axioms BlockLearn.Cell.endpoint_error
#check BlockLearn.Cell.Motion.mk
#check BlockLearn.Cell.depth
#check BlockLearn.Cell.Safe.expansion
#check BlockLearn.Cell.variation
#check BlockLearn.Cell.learner
#print axioms CellLie.lie_mass
#print axioms CellLie.lie_degree
#print axioms CellLie.eval_lip
#print axioms CellLie.diff
#print axioms CellLie.series_mul
#print axioms CellLie.Small.weighted
#print axioms CellLie.remaining
#print axioms CellLie.Small.tail
#print axioms BlockLearn.Cell.depth
#print axioms BlockLearn.Cell.Safe.budget
#print axioms BlockLearn.Cell.formal_ode
#print axioms BlockLearn.Cell.Safe.expansion
#print axioms Chart.Tubes.complex_lip
#print axioms Chart.Tubes.flow_lip
#print axioms BlockLearn.Cell.Motion.at_mesh
#print axioms BlockLearn.Cell.from_tubes
#print axioms BlockLearn.Cell.Disk.slope
#print axioms BlockLearn.Cell.line_disk
#print axioms BlockLearn.Cell.label_disk
#print axioms BlockLearn.Cell.variation
#print axioms BlockLearn.Cell.learner
#check BlockLearn.Reference.Cells.mk
#check BlockLearn.Reference.Cells.inverse
#check BlockLearn.Reference.Cells.transport_cancel
#check BlockLearn.Cell.local_jets
#print axioms BlockLearn.JetLinear.formal_ode
#print axioms BlockLearn.JetSeam.U_sum
#print axioms BlockLearn.JetSeam.U_tail
#print axioms BlockLearn.JetInv.graph
#print axioms BlockLearn.JetInv.volume
#print axioms BlockLearn.JetInv.inverse
#print axioms BlockLearn.JetInv.transport
#print axioms BlockLearn.JetTail.Agree.tail
#print axioms BlockLearn.JetTail.jet_dbl_series
#print axioms BlockLearn.JetQuadratic.quadratic
#print axioms BlockLearn.Reference.Cells.valid
#print axioms BlockLearn.Reference.ode_cancel
#print axioms BlockLearn.Reference.Cells.transport_cancel
#print axioms BlockLearn.Reference.Cells.diagonal_cancel
#print axioms BlockLearn.Reference.Cells.assemble
#print axioms BlockLearn.Reference.uniform_budget
#print axioms BlockLearn.Cell.local_jets
#check BlockLearn.Setup.Data.Bounds.mk
#check BlockLearn.Setup.state_column
#check BlockLearn.Setup.Data.tangent
#check BlockVolume.source_inverse
#print axioms BlockLearn.Budget.compose
#print axioms BlockLearn.Setup.Data.common
#print axioms BlockLearn.Setup.Data.local_estimates
#print axioms BlockLearn.Setup.batch_calls
#print axioms BlockLearn.Setup.Data.tangent
#print axioms BlockLearn.Setup.compile
#print axioms BlockLearn.Setup.state_column
#print axioms BlockVolume.graph_eq
#print axioms BlockVolume.source_inverse
#check BlockLearn.Setup.attempt
#check BlockLearn.Size.verifier
#check BlockLearn.Form.Local.mk
#check BlockLearn.Form.Funding.mk
#check BlockLearn.Form.success
#print axioms BlockLearn.Flat.previous_eq
#print axioms BlockLearn.Flat.Subst.inverse_eq
#print axioms BlockLearn.Setup.matched
#print axioms BlockLearn.Setup.Scale.launch
#print axioms BlockLearn.Size.compiled
#print axioms BlockLearn.Size.verifier
#print axioms BlockLearn.Form.read_coeff
#print axioms BlockLearn.Form.repaired
#print axioms BlockLearn.Form.Near.adj
#print axioms BlockLearn.Form.close
#print axioms BlockLearn.Form.success
#check BlockLearn.Search.run
#check BlockLearn.Search.scheduled
#print axioms BlockLearn.Setup.clip_bound
#print axioms BlockLearn.Search.bounded
#print axioms BlockLearn.Search.scheduled
#check BlockLearn.InputBits.mk
#check BlockLearn.Setup.solves
#check BlockLearn.Setup.taylor_bits
#check BlockLearn.Heights.arrays
#check BlockLearn.Heights.Tests.mk
#check BlockLearn.Heights.trial
#print axioms BlockLearn.Bits.binary
#print axioms BlockLearn.Setup.solves
#print axioms BlockLearn.Setup.taylor_bits
#print axioms BlockLearn.Setup.column_bits
#print axioms BlockLearn.Fold.partial_dot
#print axioms BlockLearn.InputBits.launch_bits
#print axioms BlockLearn.Heights.arrays
#print axioms BlockLearn.Heights.verifier
#print axioms BlockLearn.Heights.readout
#print axioms BlockLearn.Heights.trial
#check BlockLearn.Setup.Data.Analytic.mk
#check BlockLearn.Uniform.Range.mk
#check BlockLearn.Uniform.Promised.mk
#print BlockLearn.Uniform.Horizon
#print BlockLearn.Uniform.Result
#check BlockLearn.Uniform.scheduled
#check BlockLearn.Uniform.search
#print axioms BlockLearn.Uniform.threshold
#print axioms BlockLearn.Uniform.bounds
#print axioms BlockLearn.Uniform.small_error
#print axioms BlockLearn.Uniform.funds
#print axioms BlockLearn.Uniform.search
#check BlockLearn.Binary.encoded
#check BlockLearn.Binary.written
#print axioms BlockLearn.Binary.written
#check BlockLearn.Binary.Engine.machine
#check BlockLearn.Binary.Engine.execute
#print BlockLearn.Binary.Engine.Trial
#check BlockLearn.Binary.Engine.compose
#print axioms BlockLearn.Binary.result
#print axioms BlockLearn.Binary.encoded
#print axioms BlockLearn.Binary.Engine.execute
#print axioms BlockLearn.Binary.Engine.compose
#print BlockLearn.Binary.Code.Runs
#print BlockLearn.Binary.Fast
#check BlockLearn.Binary.Fast.iterate
#check BlockLearn.Binary.Scan.query
#check BlockLearn.Binary.Scan.list
#check BlockLearn.Binary.Budget.decode
#check BlockLearn.Binary.Budget.emit
#check BlockLearn.Binary.Trial.size
#print BlockLearn.Binary.Trial.Columns
#print BlockLearn.Binary.Trial.Readout
#print BlockLearn.Binary.Trial.Verifier
#check BlockLearn.Binary.Trial.assemble
#print axioms BlockLearn.Binary.Fast.iterate
#print axioms BlockLearn.Binary.Scan.query
#print axioms BlockLearn.Binary.Scan.list
#print axioms BlockLearn.Binary.Budget.decode
#print axioms BlockLearn.Binary.Budget.emit
#print axioms BlockLearn.Binary.Trial.size
#print axioms BlockLearn.Binary.Trial.assemble
#check BlockLearn.Binary.Fast.recur
#check BlockLearn.Binary.Mag.plus
#check BlockLearn.Binary.Mag.minus
#check BlockLearn.Binary.Mag.times
#check BlockLearn.Binary.Mag.divide
#check BlockLearn.Binary.Mag.gcd
#check BlockLearn.Binary.Mag.root
#check BlockLearn.Binary.Signed.floorDiv
#check BlockLearn.Binary.Fraction.normalize
#check BlockLearn.Binary.Fraction.plus
#check BlockLearn.Binary.Fraction.times
#check BlockLearn.Binary.Fraction.divide
#check BlockLearn.Binary.Fraction.power
#check BlockLearn.Binary.Fraction.chopped
#check BlockLearn.Binary.Fraction.inverseRoot
#check BlockLearn.Binary.Input.launch_fast
#check BlockLearn.Binary.Trial.stencil
#check BlockLearn.Binary.Trial.clip
#check BlockLearn.Binary.Snapshot.read
#check BlockLearn.Binary.Report.agrees
#check BlockLearn.Binary.Report.gates
#print BlockLearn.Binary.Trial.Samples
#print BlockLearn.Binary.Trial.Networks
#check BlockLearn.Binary.Trial.array_reduction
#print axioms BlockLearn.Binary.Fast.recur
#print axioms BlockLearn.Binary.Mag.divide
#print axioms BlockLearn.Binary.Mag.gcd
#print axioms BlockLearn.Binary.Fraction.normalize
#print axioms BlockLearn.Binary.Fraction.power
#print axioms BlockLearn.Binary.Fraction.chopped
#print axioms BlockLearn.Binary.Fraction.inverseRoot
#print axioms BlockLearn.Binary.Trial.stencil
#print axioms BlockLearn.Binary.Trial.clip
#print axioms BlockLearn.Binary.Report.agrees
#print axioms BlockLearn.Binary.Report.gates
#print axioms BlockLearn.Binary.Trial.array_reduction
#check BlockLearn.Binary.Fast.lookup
#check BlockLearn.Binary.Fast.mapWith
#check BlockLearn.Binary.Fast.foldRight
#check BlockLearn.Binary.Fast.generate
#check BlockLearn.Binary.Dense.fold_fits
#check BlockLearn.Binary.Dense.run_fast
#check BlockLearn.Binary.Dense.fold_eq
#check BlockLearn.Binary.Dense.contract
#check BlockLearn.Binary.Dense.eval_eq
#check BlockLearn.Binary.Dense.sample_fast
#check BlockLearn.Binary.Dense.sample_eq
#check BlockLearn.Binary.Pass.gather
#check BlockLearn.Binary.Dense.readArrays
#check BlockLearn.Binary.Dense.readSamples
#check BlockLearn.Binary.Trial.samples
#check BlockLearn.Binary.Trial.roundedReadout
#print BlockLearn.Binary.Trial.Tests
#check BlockLearn.Binary.Trial.remaining
#print axioms BlockLearn.Binary.Fast.generate
#print axioms BlockLearn.Binary.Dense.fold_fits
#print axioms BlockLearn.Binary.Dense.run_fast
#print axioms BlockLearn.Binary.Dense.contract
#print axioms BlockLearn.Binary.Dense.eval_eq
#print axioms BlockLearn.Binary.Dense.sample_eq
#print axioms BlockLearn.Binary.Pass.gather
#print axioms BlockLearn.Binary.Dense.readSamples
#print axioms BlockLearn.Binary.Trial.samples
#print axioms BlockLearn.Binary.Trial.roundedReadout
#print axioms BlockLearn.Binary.Trial.remaining
#check BlockLearn.Binary.Tensor.times_eq
#check BlockLearn.Binary.Tensor.Represents.inner_eq
#check BlockLearn.Binary.Tensor.Models.gram_eq
#check BlockLearn.Binary.Tensor.Models.test_eq
#check BlockLearn.Binary.Tensor.test_fast
#check BlockLearn.Binary.Sites.passes
#check BlockLearn.Binary.Sites.tests
#check BlockLearn.Binary.Trial.checked_program
#check BlockLearn.Binary.Trial.from_columns
#print axioms BlockLearn.Binary.Tensor.times_eq
#print axioms BlockLearn.Binary.Tensor.Represents.inner_eq
#print axioms BlockLearn.Binary.Tensor.Models.test_eq
#print axioms BlockLearn.Binary.Tensor.test_fast
#print axioms BlockLearn.Binary.Sites.passes
#print axioms BlockLearn.Binary.Trial.checked_program
#print axioms BlockLearn.Binary.Trial.from_columns
#check BlockLearn.Binary.Trial.from_traces
#check BlockLearn.Binary.Visit.Routines.walk
#check BlockLearn.Binary.Trial.traces
#check BlockLearn.Binary.Trial.implementation
#print BlockLearn.Binary.FiniteGuarantee
#check BlockLearn.Binary.finite_horizon
#check BlockLearn.Binary.launch_only
#print axioms BlockLearn.Binary.Scope.Has.leaf
#print axioms BlockLearn.Binary.Cache.Stored.replace
#print axioms BlockLearn.Binary.Flow.execute
#print axioms BlockLearn.Binary.Visit.Routines.walk
#print axioms BlockLearn.Binary.Visit.Seed.execute
#print axioms BlockLearn.Binary.Trial.from_traces
#print axioms BlockLearn.Binary.Trial.traces
#print axioms BlockLearn.Binary.Trial.implementation
#print axioms BlockLearn.Binary.finite_horizon
#print axioms BlockLearn.Binary.launch_only

#check Chart.Tubes.mk
#check Chart.common
#check Chart.promise
#check Chart.physical
#check Chart.mesh_promise
#check Chart.Tubes.fit
#print axioms Chart.coeff_le_mass
#print axioms Chart.mass_mul
#print axioms Chart.mass_prod
#print axioms Chart.eval_le_mass
#print axioms Chart.Bits.concentration
#print axioms Chart.weights
#print axioms Chart.combine
#print axioms Chart.assign
#print axioms Chart.glue
#print axioms Chart.analytic_normal_coeff
#print axioms Chart.two_radius
#print axioms Chart.derivative_bound
#print axioms Chart.radial_coeff
#print axioms Chart.ambient
#print axioms Chart.disk_room
#print axioms Chart.tracking_le
#print axioms Chart.mesh_le
#print axioms Chart.start_room
#print axioms Chart.chart_room
#print axioms Chart.growth_bound
#print axioms Chart.tail_cost
#print axioms Chart.cost_polynomial
#print axioms Chart.Atlas.bounded
#print axioms Chart.Atlas.truncate
#print axioms Chart.common
#print axioms Chart.Tubes.component
#print axioms Chart.Tubes.ball
#print axioms Chart.Tubes.box_bound
#print axioms Chart.Tubes.fit
#print axioms Chart.promise
#print axioms Chart.physical
#print axioms Chart.mesh_promise
#print axioms VirialClock.force
#print axioms VirialClock.virial
#print axioms VirialClock.negative
#print axioms VirialClock.speed
#print axioms VirialClock.invariant
#print axioms VirialClock.complete
#print axioms EndpointSign.endpoint
#print axioms EndpointSign.transform
#print axioms EndpointSign.compare
#print axioms EndpointSign.race
#print axioms EndpointSign.terminal
#print axioms EndpointSign.secant
#print axioms EndpointTurn.sample
#print axioms EndpointTurn.exterior
#print axioms EndpointTurn.trapped
#print axioms EndpointTurn.escape
#print axioms EndpointTurn.turn
#print axioms EndpointTurn.isolated
#print axioms EndpointTurn.crowded
#print axioms OrderExchange.pull
#print axioms OrderExchange.duration
#print axioms OrderExchange.window
#print axioms OrderExchange.ranked
#print axioms RelativeLength.longest
#print axioms RelativeLength.pair
#print axioms RelativeLength.duration
#print axioms PerimeterClock.ceiling
#print axioms PerimeterClock.weighted
#print axioms TurnBudget.pair
#print axioms TurnBudget.half
#print axioms TurnBudget.stationary
#print axioms TurnBudget.labelled
#print axioms MeanTransfer.split
#print axioms MeanTransfer.telescope
#print axioms MeanTransfer.tighten
#print axioms MeanTransfer.child
#print axioms MeanTransfer.frontier
#print axioms MeanTransfer.trap
#print axioms MeanTransfer.propagate
#print axioms GermGrid.determinant
#print axioms GermGrid.lowest
#print axioms GermGrid.select
#print axioms GermPatch.plateau
#print axioms GermPatch.tangent
#print axioms PrefixStrip.ordinary
#print axioms PrefixStrip.derivative
#print axioms PrefixStrip.drift
#print axioms PrefixStrip.shear
#print axioms DigitalTrace.first
#print axioms DigitalTrace.promote
#print axioms DigitalTrace.inherit_row
#print axioms DigitalTrace.charges
#print axioms DigitPeriod.period_test
#print axioms DigitPeriod.dimension
#print axioms DigitPeriod.blocks
#print axioms DigitPeriod.fractional
#print axioms WordCarry.force
#print axioms WordCarry.integral
#print axioms WordCarry.telescope
#print axioms WordCarry.product
#print axioms WordCarry.scan
#print axioms ColumnSign.next
#print axioms ColumnSign.correct
#print axioms ColumnSign.batch
#print axioms ColumnSign.residual
#print axioms MomentDual.horizontal
#print axioms MomentDual.contract
#print axioms MomentDual.vertical
#print axioms MomentDual.budget
#print axioms ClockMinor.independent
#print axioms ClockMinor.escape
#print axioms ReturnSpin.split
#print axioms ReturnSpin.endpoint
#print axioms ReturnSpin.change
#print axioms ReturnPhaseLoss.axial
#print axioms ReturnPhaseLoss.increment
#print axioms ReturnPhaseLoss.shear
#print axioms ReturnPhaseLoss.compensated
#print axioms ReturnAddress.range
#print axioms ReturnAddress.Read.descend
#print axioms ReturnAddress.Pass.finish
#print axioms ReturnAddress.sound
#print axioms ReturnAddress.width
#print axioms ReturnVolume.paired
#print axioms ReturnVolume.product
#print axioms ReturnVolume.entry
#print axioms ReturnVolume.transfer
#print axioms ReturnConnection.length_control
#print axioms ReturnConnection.defect_strip
#print axioms ReturnConnection.chain
#print axioms ReturnConnection.Word.telescope
#print axioms ReturnConnection.Word.derivative
#print axioms ReturnConnection.stay
#print axioms ReturnConnection.products
#print axioms Chart.Bits.concentration_at
#print axioms Chart.weights_at
#print axioms Chart.ambient_at
#print axioms Chart.common_at
#print axioms Chart.return_promise
#print axioms ReturnSource.sweep
#print axioms ReturnSource.state
#print axioms ReturnSource.response
#print axioms ReturnSource.pieces
#print axioms ReturnSource.Vanishes.small
#print axioms ReturnSource.from_jets
#print axioms ReturnSampling.inside
#print axioms ReturnSampling.disk
#print axioms ReturnSampling.norming
#print axioms ReturnSampling.uniform_return
#print axioms ReturnSampling.average
#print axioms ReturnRigidity.shorter
#print axioms ReturnRigidity.slope
#print axioms ReturnRigidity.descend
#print axioms ReturnRigidity.modulus
#print axioms ReturnRigidity.jets
#print axioms ReturnRigidity.divisor
#print axioms ReturnRigidity.boundary
#print axioms ReturnRigidity.improve
#print axioms ReturnGroup.of_modulus
#print axioms ReturnGroup.of_visits
#print axioms ReturnGroup.physical_time
#print axioms ReturnGroup.restricted
#print axioms ReturnGroup.constrained
#print axioms ReturnGroup.section_at
#print axioms ReturnGroup.on_closure
#print axioms ReturnGroup.propagated
#print axioms ReturnGroup.from_launch
#print axioms ReturnGroup.flight
#print axioms ReturnCell.Constrained.returns
#print axioms ReturnCell.Returns.rotation
#print axioms ReturnCell.Germ.intertwine
#print axioms ReturnCell.Germ.bounded
#print axioms ReturnCell.Local.patches
#print axioms ReturnCell.Geometry.common
#print axioms ReturnCell.Geometry.promised
#print axioms ReturnCell.Program.compile
#print axioms ReturnCell.sound
#print axioms ReturnCell.predict
#print axioms ReturnRows.RealRows.promote
#print axioms ReturnRows.Coordinates.frozen
#print axioms ReturnRows.control
#print axioms ReturnRows.Coordinates.transport
#print axioms ReturnRows.Coordinates.patches
#print axioms ReturnCell.Patched.common
#print axioms ReturnRows.predict
#print axioms ReturnRows.Sheets.carry
#print axioms ReturnRows.Sheets.coordinates
#print axioms ReturnRows.static_predict
#print axioms PredictionTarget.section_of_germ
#print axioms PredictionTarget.SectionRows.germChart
#print axioms PredictionTarget.LocalCoordinates.recenterOn
#print axioms ReturnRows.Pattern.propagate
#print axioms ReturnRows.Pattern.shifts
#print axioms ReturnRows.Pattern.stable
#print axioms ReturnRows.Shifts.continuous
#print axioms ReturnRows.Pattern.approaches
#print axioms ReturnRows.Pattern.immersion
#print axioms ReturnRows.Pattern.cover
#print axioms ReturnRows.Pattern.charts
#print axioms ReturnRows.real_predict
#print axioms ReturnRows.undo
#print axioms ReturnRows.Mesh.pull
#print axioms ReturnRows.Window.visits
#print axioms ReturnRows.Window.bridge
#print axioms ReturnRows.Window.agree
#print axioms ReturnRows.Window.pattern
#print axioms ReturnRows.Pattern.recurrent
#print axioms ReturnRows.Pattern.minimal
#print axioms ReturnRows.Pattern.wait
#print axioms ReturnRows.single_iff
#print axioms ReturnRows.single_predict
#print axioms ReturnRows.Pattern.branches
#print axioms ReturnRows.Branches.window
#print axioms ReturnRows.Window.enclosure
#print axioms ReturnRows.finite_iff
#print axioms ReturnRows.finite_predict
#print axioms ReturnCell.BoundedKernel.action
#print axioms ReturnRows.Landing.transfer
#print axioms ReturnRows.Landing.limits
#print axioms ReturnRows.Landing.bounded
#print axioms ReturnRows.Block.affine
#print axioms ReturnRows.Block.add
#print axioms ReturnRows.Landing.spectrum_iff
#print axioms ReturnRows.LocalLaw.identity
#print axioms ReturnRows.Mesh.balanced
#print axioms ReturnRows.drift_step
#print axioms ReturnRows.LocalLaw.hol
#print axioms ReturnRows.LocalLaw.constant
#print axioms ReturnRows.vanishing
#print axioms ReturnRows.LocalLaw.large
#print axioms ReturnRows.LocalLaw.isotropic
#print axioms ReturnRows.LocalLaw.pattern
#print axioms ReturnRows.LocalLaw.rank
#print axioms ReturnRows.LocalLaw.flat
#print axioms ReturnRows.Variations.real
#print axioms ReturnRows.Variations.finite
#print axioms ReturnRows.variations_predict
#print axioms ReturnRows.Mesh.rotation
#print axioms ReturnRows.Mesh.cut
#print axioms ReturnRows.Koenigs.Small.analytic
#print axioms ReturnRows.Koenigs.Small.derivative
#print axioms ReturnRows.Koenigs.Small.scale
#print axioms ReturnRows.Koenigs.linearize
#print axioms ReturnRows.Diagonal.logarithm
#print axioms ReturnRows.Cut.decoder
#print axioms ReturnRows.Decoder.amplifier
#print axioms ReturnRows.Amplifier.limit
#print axioms ReturnRows.Amplifier.localLaw
#print axioms ReturnRows.Landing.cut
#print axioms ReturnRows.LocalLaw.diagonal
#print axioms ReturnRows.LocalLaw.pairs
#print axioms ReturnRows.stateTest_iff
#print axioms ReturnRows.states_iff
#print axioms ReturnRows.StateReturns.finite
#print axioms ReturnRows.states_predict
#print axioms ReturnRows.analytic_primitive
#print axioms ReturnRows.Velocity.kernel
#print axioms ReturnRows.Carries.along
#print axioms ReturnRows.Carries.action
#print axioms ReturnRows.ApproachControl.action
#print axioms ReturnRows.Carries.localSum
#print axioms ReturnRows.denseFrom
#print axioms ReturnRows.Cut.inverse
#print axioms ReturnRows.LocalSum.full
#print axioms ReturnRows.LocalSum.localLaw
#print axioms ReturnRows.OrbitRows.nearby
#print axioms ReturnRows.OrbitRows.fixed
#print axioms ReturnRows.OrbitRows.carries
#print axioms ReturnRows.OrbitRows.comparable
#print axioms ReturnRows.OrbitRows.reach_iff
#print axioms ReturnRows.OrbitRows.coframe
#print axioms ReturnRows.Coframe.localLaw
#print axioms ReturnRows.Coframe.stateTest
#print axioms ReturnRows.LocalLaw.real
#print axioms ReturnRows.RowReturns.real
#print axioms ReturnRows.RowReturns.finite
#print axioms ReturnRows.rows_predict
#print axioms ReturnRows.Mixed.strict
#print axioms ReturnRows.Mixed.integrate
#print axioms ReturnRows.Mixed.difference
#print axioms ReturnRows.ShiftTest.patch
#print axioms ReturnRows.ShiftTest.Patch.transfer
#print axioms ReturnRows.ShiftTest.Patch.along
#print axioms ReturnRows.ShiftTest.Patch.segment
#print axioms ReturnRows.ShiftTest.Patch.mixed
#print axioms ReturnRows.ShiftTest.Patch.symmetry
#print axioms ReturnRows.ShiftTest.Patch.unique
#print axioms ReturnRows.ShiftTest.Patch.closed
#print axioms ReturnRows.ShiftTest.Patch.decoder
#print axioms ReturnRows.ShiftTest.Patch.pairs
#print axioms ReturnRows.ShiftTest.localLaw
#print axioms ReturnRows.Cut.normalize
#print axioms ReturnRows.NormalRows.send
#print axioms ReturnRows.NormalRows.rays
#print axioms ReturnRows.NormalRows.shifts
#print axioms ReturnRows.LocalLaw.shifts
#print axioms ReturnRows.shiftTest_iff
#print axioms ReturnRows.OrbitRows.readings
#print axioms ReturnRows.Readings.shifts
#print axioms ReturnRows.ShiftTest.geometry
#print axioms ReturnRows.ShiftReturns.real
#print axioms ReturnRows.ShiftReturns.finite
#print axioms ReturnRows.shifts_predict
#print axioms PredictionTarget.mixed_bound
#print axioms ReturnRows.Series.pack
#print axioms ReturnRows.Series.series_limit
#print axioms ReturnRows.Series.coeff_bound
#print axioms ReturnRows.Series.expand
#print axioms ReturnRows.Series.Windows.states
#print axioms ReturnRows.Series.States.extend
#print axioms ReturnRows.Series.States.continuous
#print axioms ReturnRows.Series.States.rotation
#print axioms ReturnRows.Series.States.translate
#print axioms ReturnRows.Series.States.frame
#print axioms ReturnRows.Series.minimum
#print axioms ReturnRows.Series.States.landing
#print axioms ReturnRows.Landing.rays
#print axioms ReturnRows.Landing.links
#print axioms ReturnRows.Series.limitRead
#print axioms ReturnRows.Series.moving
#print axioms ReturnRows.Series.telescope
#print axioms ReturnRows.Series.States.cut
#print axioms ReturnRows.Series.States.variation
#print axioms ReturnRows.Series.States.increment
#print axioms ReturnRows.Series.States.near
#print axioms ReturnRows.Series.States.progression
#print axioms ReturnRows.Series.States.short
#print axioms ReturnRows.Series.Along.unit
#print axioms ReturnRows.Series.States.resolve
#print axioms ReturnRows.Series.States.recover
#print axioms ReturnRows.Series.States.analyticSlope
#print axioms ReturnRows.Series.States.shifts
#print axioms ReturnRows.ShiftTest.of_links
#print axioms ReturnRows.Series.States.localLaw
#print axioms ReturnRows.SeriesReturns.real
#print axioms ReturnRows.SeriesReturns.finite
#print axioms ReturnRows.series_predict
#print axioms ReturnRows.WindowReturns.series
#print axioms ReturnRows.windows_predict
#print axioms ReturnRows.Series.Moment.readout
#print axioms ReturnRows.Series.Moment.mass
#print axioms ReturnRows.Series.Moment.poly_bound
#print axioms ReturnRows.Series.Moments.windows
#print axioms ReturnRows.Series.Moment.higher
#print axioms ReturnRows.Series.Moment.order_bound
#print axioms ReturnRows.Series.States.moments
#print axioms ReturnRows.Series.moments_iff
#print axioms ReturnRows.Series.Secant.rescale
#print axioms ReturnRows.MomentReturns.windows
#print axioms ReturnRows.SeriesReturns.moments
#print axioms ReturnRows.moments_predict
#print axioms ReturnRows.Symmetry.step
#print axioms ReturnRows.Symmetry.along
#print axioms ReturnRows.Symmetry.time
#print axioms ReturnRows.Symmetry.spin
#print axioms ReturnRows.Probe.column
#print axioms ReturnRows.Probes.frame
#print axioms ReturnRows.Probes.patch
#print axioms ReturnRows.Frame.compose
#print axioms ReturnRows.Frame.transfer
#print axioms ReturnRows.Mesh.detect
#print axioms ReturnRows.Frame.transport
#print axioms ReturnRows.Frame.velocity
#print axioms ReturnRows.Series.from_point
#print axioms ReturnRows.Frame.rotation
#print axioms ReturnRows.Frame.send
#print axioms ReturnRows.Frame.both
#print axioms ReturnRows.Frame.landing
#print axioms ReturnRows.Frame.shifts
#print axioms ReturnRows.Probes.localLaw
#print axioms ReturnRows.Mesh.approach
#print axioms ReturnRows.ProbeReturns.real
#print axioms ReturnRows.probes_predict
#print axioms ReturnRows.ShiftTest.Patch.unique_of_axes
#print axioms ReturnRows.Frame.identify
#print axioms ReturnRows.Frame.germs
#print axioms ReturnRows.Frame.destination
#print axioms ReturnRows.Frame.formula
#print axioms ReturnRows.Frame.control
#print axioms ReturnRows.Frame.sustain
#print axioms ReturnRows.Frame.width
#print axioms ReturnRows.Frame.windows
#print axioms ReturnRows.Series.analytic_cancels
#print axioms ReturnRows.Column.probe
#print axioms ReturnRows.Series.States.response_eq
#print axioms ReturnRows.Probes.history
#print axioms ReturnRows.Probes.links
#print axioms ReturnRows.probes_iff
#print axioms ReturnRows.ThreeReturns.series
#print axioms ReturnRows.three_predict

#print PredictionTarget.R16c
#print axioms PredictionTarget.CellScale.exactStep
#print axioms PredictionTarget.CellScale.Patches.rephase
#print axioms PredictionTarget.CellScale.chord
#print axioms PredictionTarget.CellScale.physical
#print axioms PredictionTarget.CellScale.inverseMesh
#print axioms PredictionTarget.CellScale.Result.orbit
#print axioms PredictionTarget.CellScale.Tubular.stencil
#print axioms PredictionTarget.CellScale.Control.disk
#print axioms PredictionTarget.CellScale.prepare
#print axioms PredictionTarget.CellScale.prepared_fraction
#print axioms PredictionTarget.CellDegree.restrict
#print axioms PredictionTarget.CellDegree.degree
#print axioms PredictionTarget.CellDegree.visible
#print axioms PredictionTarget.CellDegree.scaled_motion
#print axioms PredictionTarget.CellDegree.interior
#print axioms PredictionTarget.CellDegree.select
#print axioms FormatGrid.Problem.jet_degree
#print axioms FormatGrid.Problem.finite_test
#print axioms FormatGrid.exceptional
#print axioms FormatGrid.zeros
#print axioms FormatGrid.fixed
#print axioms FormatGrid.formats
#print axioms FormatGrid.threshold_size
#print axioms FormatGrid.threshold_budget
#print axioms FormatGrid.growing
#print axioms BoxInterpolation.mixed
#print axioms BoxCheck.Build.ordinary
#print axioms BoxCheck.Build.schedule
#print axioms BoxCheck.Build.accepted
#print axioms BoxCheck.Build.compose
#print axioms BoxCheck.Build.certified
#print axioms PredictionTarget.Restart.common
#print axioms PredictionTarget.launch_germ
#print axioms PredictionTarget.LaunchGerm.disk
#print axioms PredictionTarget.normalized_room
#print axioms PredictionTarget.Stable.nodes
#print axioms PredictionTarget.node_fraction
#print axioms BoxInterpolation.row_bound
#print axioms BoxInterpolation.exact_tensor
#print axioms BoxInterpolation.stability
#print axioms BoxCheck.Build.entry_eq
#print axioms BoxCheck.Build.joined_combine
#print axioms BoxCheck.Build.coefficients
#print axioms BoxCheck.Build.budget
#print axioms BoxCheck.Build.paid_bound
#print axioms BoxCheck.Build.paid_oscillation
#print axioms BoxCheck.Build.guarded
#print axioms BoxCheck.Build.reaches
#print axioms BoxCheck.Build.scheduled
#print axioms BoxCheck.Build.kernel_accuracy
#print axioms BoxCheck.certified
#print axioms BoxCheck.reciprocal_bound
#check BoxCheck.interval
#print axioms BoxCheck.interval
#print axioms BoxCheck.sound
#print axioms BoxCheck.readout_eq
#print axioms BoxCheck.stable_answer
#print axioms BoxCheck.oracle
#print PredictionTarget.Predicts
#print PredictionTarget.Paid
#print PredictionTarget.Constructs
#check PredictionTarget.of_spatial_family
#print axioms PredictionTarget.center_zero
#print axioms PredictionTarget.relative
#print axioms PredictionTarget.first_row
#print axioms PredictionTarget.graph_transfer
#print axioms PredictionTarget.interval_of_checks
#print axioms PredictionTarget.of_local_family
#print axioms PredictionTarget.of_spatial_family
#print PredictionTarget.Algorithm
#check PredictionTarget.of_horizons
#print axioms PredictionTarget.Fixed.promised
#print axioms PredictionTarget.paid_search
#print axioms PredictionTarget.Cells.arc_bound
#print axioms PredictionTarget.quadratic_budget
#print axioms PredictionTarget.of_horizons
#print PredictionTarget.Window
#print PredictionTarget.Restart
#check PredictionTarget.of_tubes
#print axioms PredictionTarget.cell_range
#print axioms PredictionTarget.Restart.nearby
#print axioms PredictionTarget.of_tubes
#print PredictionTarget.RealFlow
#print PredictionTarget.RealTubes
#print PredictionTarget.JetLaw
#print axioms PredictionTarget.jetLaw
#check PredictionTarget.of_real_tubes
#print axioms PredictionTarget.unit_bound
#print axioms PredictionTarget.RealFlow.motion
#print axioms PredictionTarget.RealTubes.restart
#print axioms PredictionTarget.of_real_tubes
#print PredictionTarget.Patches
#print PredictionTarget.Tangent
#print PredictionTarget.PhaseBounds
#check PredictionTarget.of_stable
#print axioms PredictionTarget.analytic_series
#print axioms PredictionTarget.iterate_analytic
#print axioms PredictionTarget.step_arc
#print axioms PredictionTarget.path_of_iterates
#print axioms PredictionTarget.quadratic_tail
#print axioms PredictionTarget.chord_bound
#print axioms PredictionTarget.graph_bend
#print axioms PredictionTarget.graph_drift
#print axioms PredictionTarget.Patches.tube
#print axioms PredictionTarget.Patches.real
#print axioms PredictionTarget.StableAt.track
#print axioms PredictionTarget.Stable.realTubes
#print axioms PredictionTarget.sample_orbit
#print axioms PredictionTarget.PhaseBounds.stable
#print axioms PredictionTarget.of_stable
#print PredictionTarget.LocalDynamics
#print PredictionTarget.Excursion
#print axioms PredictionTarget.extend_real
#print axioms PredictionTarget.phase_readout
#print axioms PredictionTarget.angles_periodic
#print axioms PredictionTarget.angles_inside
#print axioms PredictionTarget.PeriodicImage.retract
#print axioms PredictionTarget.PeriodicImage.uniform
#print axioms PredictionTarget.PeriodicImage.strip
#print axioms PredictionTarget.phase_identity
#print axioms PredictionTarget.Strip.translate
#print axioms PredictionTarget.Strip.centers
#print axioms PredictionTarget.Strip.bounded
#print axioms PredictionTarget.LocalDynamics.estimates
#print axioms PredictionTarget.PhaseEstimates.bounds
#print axioms PredictionTarget.algorithm_of_programs
#print PredictionTarget.Geometry
#print PredictionTarget.MiddleTest
#print axioms PredictionTarget.Flag.step
#print axioms PredictionTarget.Flag.control
#print axioms PredictionTarget.Flag.growth
#print axioms PredictionTarget.Moving.excursion
#print axioms PredictionTarget.Moving.tangent
#print axioms PredictionTarget.CellFrames.dynamics
#print axioms PredictionTarget.RealFlag.extend
#print axioms PredictionTarget.Atlas.step
#print axioms PredictionTarget.Atlas.frames
#print axioms PredictionTarget.Atlas.aligned
#print axioms PredictionTarget.cell_bias
#print axioms PredictionTarget.step_bias
#print axioms PredictionTarget.Atlas.last
#print axioms PredictionTarget.Atlas.fixed
#print axioms PredictionTarget.Geometry.frames
#print PredictionTarget.StaticGeometry
#print PredictionTarget.StaticRows
#print axioms PredictionTarget.joint_hol
#print axioms PredictionTarget.slice_smooth
#print axioms PredictionTarget.slice_eq
#print axioms PredictionTarget.path_graph
#print axioms PredictionTarget.Room.variational
#print axioms PredictionTarget.step_symplectic
#print axioms PredictionTarget.cell_moment
#print axioms PredictionTarget.step_moment
#print axioms PredictionTarget.launch_span
#print axioms PredictionTarget.sheet_stamp
#print axioms PredictionTarget.StaticRows.pushed
#print axioms PredictionTarget.Atlas.middle
#print axioms PredictionTarget.StaticGeometry.geometry
#print axioms PredictionTarget.SectionRows.real
#print axioms PredictionTarget.complex_inverse
#print axioms PredictionTarget.SectionRows.localChart
#print axioms PredictionTarget.LocalCoordinates.recenter
#print axioms PredictionTarget.RowCriterion.static
#print axioms PredictionTarget.rotation_bracket
#print axioms PredictionTarget.mass_kernel
#print axioms PredictionTarget.axes_read
#print axioms PredictionTarget.section_of_isotropic
#print axioms PredictionTarget.sheet_rank
#print axioms PredictionTarget.sheet_iso
#print axioms PredictionTarget.Nonresonant.constant
#print axioms PredictionTarget.isotropic_of_constant
#print axioms PredictionTarget.Turns.moment_eq
#print axioms PredictionTarget.Turns.isotropic
#check PredictionTarget.Turns.static
#print axioms PredictionTarget.Turns.static
section
open BlockLearn.Binary.Dictionary
#print axioms solve_fast
#print axioms solve_eq
#print axioms select_fast
#print axioms select_eq
#print axioms exchange_fast
#print axioms exchange_eq
#print axioms first_store
#print axioms probe_fast
#print axioms probe_eq
#print axioms save_fast
#print axioms save_eq
#print axioms hit_fast
#print axioms hit_eq
#print axioms cap_fast
#check row_fast
#print axioms row_fast
end

#print axioms TorusBlocks.fiber_iff
#print axioms TorusBlocks.finite_fiber
#print axioms TorusBlocks.no_residual
#print axioms TorusBlocks.shear
#print axioms TorusBlocks.forced
#print axioms TorusBlocks.damped
#print axioms TorusBlocks.graph_row
#print axioms TorusBlocks.lift_bound
#print axioms TorusBlocks.glue

#print axioms PlanetaryBlocks.budget
#print axioms PlanetaryBlocks.distinct
#print axioms PlanetaryBlocks.locate
#print axioms PlanetaryBlocks.fraction
#print axioms PlanetaryBlocks.horizons
#print axioms PlanetaryBlocks.grid_theorem
#print axioms PlanetaryBlocks.tube
#print axioms PlanetaryBlocks.retract
#print axioms PlanetaryBlocks.coefficient
#print axioms PlanetaryBlocks.chart_bound
#print axioms PlanetaryBlocks.normal_tail
#print axioms BinaryClearance.hit
#print axioms BinaryClearance.clearance
#print axioms BinaryClearance.both
#print axioms BinaryClearance.probe
#print axioms BinaryClearance.velocity
#print axioms EightSuspension.straighten
#print axioms EightSuspension.no_period
#print axioms EightSuspension.uniform
#print axioms EightSuspension.grid
#print axioms EightSuspension.margin
#print axioms EightTilt.axes
#print axioms EightTilt.mixed
#print axioms EightTilt.polar
#print axioms EightTilt.quartic
#print axioms EightTilt.twist
#print axioms ReturnStrip.block_add
#print axioms ReturnStrip.turn_disk
#print axioms ReturnStrip.power_tail
#print axioms ReturnStrip.patch_grid
#print axioms ReturnStrip.one_percent
#print axioms ReturnChain.product
#print axioms ReturnChain.ramp_step
#print axioms ReturnChain.fraction
#print axioms ReturnSign.match_speed
#print axioms ReturnSign.attenuation
#print axioms ReturnSign.same
#print axioms ReturnSign.resolve
#print axioms ReturnSign.incompatible
#print axioms ReturnSign.endpoint
#print axioms Survivor.packing
#print axioms Survivor.rates
#print axioms Survivor.clock
#print axioms ReturnTrace.occupation
#print axioms ReturnTrace.strip
#print axioms ReturnTrace.staircase
#print axioms ParabolicSection.thin
#print axioms ParabolicSection.sheet
#print axioms ParabolicSection.obstruction
#print axioms ParabolicSection.arc
#print axioms ParabolicSection.period_le
#print axioms ParabolicSection.circle
#print axioms CaptureTrace.side
#print axioms CaptureTrace.mass
#print axioms CaptureTrace.noSpike
#print axioms CaptureTrace.pressure
#print axioms CaptureTrace.barrier

#print axioms DateMetric.feedback
#print axioms DateMetric.energy
#print axioms DateMetric.backward
#print axioms DateMetric.return_bound
#print axioms DateMetric.periodic_lower
#print axioms DateMetric.coercive
#print axioms DateMetric.discounted
#print axioms DateMetric.verify
#print axioms DateMetric.budget_iff

#print axioms FixedTape.aw_kinetic
#print axioms FixedTape.no_similarity
#print axioms FixedTape.noShift
#print axioms FixedTape.sweep
#print axioms FixedTape.correct
#print axioms FixedTape.pair_gap

#print axioms ReturnBoxes.incompatible
#print axioms ReturnBoxes.width
#print axioms ReturnBoxes.thin_strip
#print axioms ReturnBoxes.cut
#print axioms ReturnBoxes.product_error
#print axioms ReturnBoxes.node
#print axioms ReturnBoxes.boundary
#print axioms ReturnBoxes.no_exit
#print axioms ReturnString.transfer
#print axioms ReturnString.frame_run
#print axioms ReturnString.split_defect
#print axioms ReturnString.cover
#print axioms ReturnString.absorb
#print axioms ReturnString.join
#print axioms ReturnString.roof
#print axioms ReturnString.seam
#print axioms ReturnTower.cut
#print axioms ReturnTower.assemble
#print axioms ReturnTower.covered
#print axioms ReturnTower.level
#print axioms ReturnTower.Check.sound
#print axioms ReturnTower.Box.sound
#print axioms ReturnTower.Box.finish
#print axioms ReturnTower.Box.finish_runs
#print axioms ReturnMesh.finite_mesh
#print axioms ReturnMesh.rational_nodes
#print axioms ReturnMesh.digit_box
#print axioms ReturnArc.discrete
#print axioms ReturnArc.on_leaf
#print axioms ReturnArc.local_error
#print axioms ReturnArc.track
#print axioms ReturnArc.sound
#print axioms ReturnArc.signed
#print axioms ReturnPower.dot_bits
#print axioms ReturnPower.volume_le
#print axioms ReturnPower.accuracy
#print axioms ReturnPower.succeeds
#print axioms ReturnPower.sound
#print axioms ReturnPower.freeze
#print axioms ReturnPower.succeeds_near
#print axioms ReturnPower.certified
#print axioms ReturnPower.polynomial_growth
#print axioms ReturnPower.terminal
#print axioms ReturnPower.periodic_signed
#print axioms ReturnShear.analytic
#print axioms ReturnShear.periodic
#print axioms ReturnShear.growth
#print axioms ReturnShear.separated
#print axioms ReturnShear.obstruction
#print axioms ReturnShear.gate_fails
#print axioms ReturnTarget.Carrier.resonance
#print axioms ReturnTarget.Torus.arc
#print axioms ReturnTarget.finite_search
#print ReturnTarget.R14e

#print axioms SharedCurves.budget
#print axioms SharedCurves.visible
#print axioms SharedCurves.incidence
#print axioms SharedCurves.table
#print axioms SharedCurves.rank
#print axioms SharedCurves.tone_inner
#print axioms SharedCurves.bins
#print axioms SharedCurves.detune
#print axioms SharedCurves.leakage
#print axioms SharedCurves.peak
#print axioms SharedCurves.separated
#print axioms SharedCurves.dictionary
#print axioms SharedCurves.pad_norm
#print axioms SharedCurves.pad_bin
#print axioms SharedCurves.raw_peak
#print axioms SharedCurves.samples
#print axioms SharedCurves.rounded_phase
#print axioms SharedCurves.demodulate
#print axioms SharedCurves.distinct_bins
#print axioms SharedCurves.Line.hit
#print axioms SharedCurves.spectral
#print axioms FrequencyPairs.samples
#print axioms PairedCurves.split
#print axioms PairedCurves.twist
#print axioms PairedCurves.distinct
#print axioms PairedCurves.correlation
#print axioms PairedCurves.bank
#print axioms PairedCurves.obstruction
#print axioms MatchedRates.ratio
#print axioms MatchedRates.weighted
#print axioms MatchedRates.readout
#print axioms MatchedRates.uniform
#print axioms MatchedRates.verify
#print axioms MatchedRates.matched
#print axioms RowLabel.cancel
#print axioms RowLabel.product
#print axioms RowLabel.rotate
#print axioms RowLabel.recover
#print axioms RowLabel.tag
#print axioms RowLabel.depth
#print axioms RowLabel.displacement
#print axioms ShortLabel.chord
#print axioms ShortLabel.attenuation
#print axioms ShortLabel.stop
#print axioms ShortLabel.pass
#print axioms ShortLabel.locate
#print axioms ShortLabel.quotient
#print axioms ShortLabel.rotated
#print axioms ShortLabel.sign
#print axioms ShortLabel.bisect
#print axioms ShortLabel.recover
#print axioms ShortLabel.indistinguishable
#print axioms RateRefinement.bound
#print axioms RateRefinement.integral_iff
#print axioms RateRefinement.refine_disk
#print axioms RateRefinement.refine_frame
#print axioms RateRefinement.snap
#print axioms RateRefinement.sums
#print axioms CellSpectrum.weak
#print axioms CellSpectrum.gate
#print axioms CellSpectrum.pairing
#print axioms CellSpectrum.reverse
#print axioms CellSpectrum.primitive_eq
#print axioms CellSpectrum.crossing
#print axioms PointResponse.response
#print axioms PointGrid.short
#print axioms PointGrid.select
#print axioms LagBand.Band.mul
#print axioms LagBand.Band.integral
#print axioms LagBand.derivative
#print axioms LagBand.profiles
#print axioms LagBand.aligned
#print axioms LagBand.transfer
#print axioms Correction.Jet.subst
#print axioms Correction.Edge.bounded
#print axioms Correction.Data.bracket
#print axioms Correction.Data.weight
#print axioms Correction.Data.finite
#print axioms PhaseAmplitude.horizon
#print axioms PhaseAmplitude.reciprocal
#print axioms PhaseAmplitude.low_mass
#print axioms PhaseAmplitude.mass
#print axioms PhaseAmplitude.error
#print axioms PhaseAmplitude.truncate
#print axioms TimeShiftGrid.third
#print axioms TimeShiftGrid.moment
#print axioms StripGrid.charge
#print axioms StripGrid.budget
#print axioms StripGrid.capture
#print axioms LambertJet.witness
#print axioms LambertJet.mixed
#print axioms Lambert.rotations
#print axioms Lambert.only_rotations
#print axioms Lambert.scalars
#print axioms Lambert.real_minor
#print axioms Lambert.no_shape
#print axioms Synchronized.noEigen
#print axioms Synchronized.separate
#print axioms Synchronized.doubling
#print axioms Synchronized.withDate
#print axioms ScalarJet.witness
#print axioms ScalarJet.nullSpin
#print axioms ScalarJet.axis
#print axioms ScalarJet.proper
#print axioms ScalarJet.sign
#print axioms ScalarSamples.analytic_window
#print axioms ScalarSamples.noise
#print axioms ScalarSamples.secant
#print axioms ScalarSamples.correct
#print axioms ImplicitGate.loops
#print axioms ImplicitGate.specialize
#print axioms ImplicitGate.correction
#print axioms ImplicitGate.stable
#print axioms ImplicitGate.budget
#print axioms ReturnIdentity.normal
#print axioms ReturnIdentity.matrix
#print axioms ReturnIdentity.separate
#print axioms ReturnIdentity.detected
#print axioms ReturnIdentity.survivesLoss
#print axioms ScalarGate.transport
#print axioms ScalarGate.particular
#print axioms ScalarGate.truncate
#print axioms ScalarGate.scalarWord
#print axioms ScalarGate.plane
#print axioms ScalarGate.mixed
#print axioms PlanetaryReturn.third
#print axioms PlanetaryReturn.fourth
#print axioms PlanetaryReturn.interval
#print axioms PlanetaryReturn.twist
#print axioms PlanetaryReturn.reference
#print axioms PlanetaryReturn.shears
#print axioms PlanetaryReturn.radial
#print axioms PlanetaryReturn.orders
#print axioms PlanetaryReturn.survives
#print axioms SharedCurves.label
#print axioms SharedCurves.slab
#print axioms SharedCurves.transfer

#print axioms ShapeDrift.skew_rate
#print axioms ShapeDrift.area_from_gram
#print axioms ShapeDrift.axial_from_area
#print axioms ShapeDrift.split_area
#print axioms ShapeDrift.marker
#print axioms ShapeDrift.align
#print axioms ShapeDrift.readout
#print axioms ShapeDrift.rotating
#print axioms ShapeDrift.column
#print axioms ShapeDrift.drift_secular
#print axioms ShapeDrift.product_defect
#print axioms ShapeDrift.strip_margin
#print axioms ShapeDrift.translated
#print axioms ShapeDrift.reverse_product

#print axioms ShapeBlocks.skew_equation
#print axioms ShapeBlocks.jet_cover
#print axioms ShapeBlocks.corrected
#print axioms ShapeBlocks.analytic_readout
#print axioms ShapeBlocks.finite_observer
#print axioms ShapeBlocks.planar_speeds
#print axioms ShapeBlocks.common_scale
#print axioms ShapeBlocks.gauge
#print axioms ShapeBlocks.spatial_kernel
#print axioms ShapeBlocks.extension
#print axioms ShapeBlocks.winding
#print axioms ShapeBlocks.readout

#print axioms SliceBlocks.kinetic
#print axioms SliceBlocks.observe
#print axioms SliceBlocks.slice_rows
#print axioms SliceBlocks.slice_nondegenerate
#print axioms SliceBlocks.pairing
#print axioms SliceBlocks.reconstruct
#print axioms SliceBlocks.sum_paths
#print axioms SliceBlocks.sum_before
#print axioms SliceBlocks.angle_error
#print axioms SliceBlocks.log_strip

#print axioms IntervalReset.extend
#print axioms IntervalReset.phase
#print axioms IntervalReset.retune
#print axioms IntervalReset.ridge
#print axioms IntervalReset.rebase
#print axioms IntervalReset.endpoint
#print axioms IntervalReset.reset
#print axioms IntervalReset.deficit
#print axioms IntervalReset.gram_lower
#print axioms IntervalReset.line_metric

#print axioms Recenter.project_pairings
#print axioms Recenter.ray_nondegenerate
#print axioms Recenter.canonical_duals
#print axioms Recenter.offset_rate
#print axioms Recenter.displacement
#print axioms Recenter.offset_constant
#print axioms Recenter.drift
#print axioms Recenter.no_contact
#print axioms Recenter.mesh
#print axioms Recenter.action_margin
#print axioms Recenter.transport
#print axioms Recenter.normal_tail
#print axioms Recenter.grid
#print axioms Recenter.horizons
#print axioms Recenter.closure_grid

#print axioms RestartTube.projected
#print axioms RestartTube.inward
#print axioms RestartTube.stabilization
#print axioms RestartTube.transport
#print axioms RestartTube.margin
#print axioms RestartTube.same_signs
#print axioms RestartTube.obstruction

#print axioms LaunchRows.capacity
#print axioms LaunchRows.pairing
#print axioms LaunchRows.phase
#print axioms LaunchRows.verify
#print axioms LaunchRows.conic
#print axioms LaunchRows.cone
#print axioms LaunchRows.contrast

#print axioms ClusterWindow.contract
#print axioms ClusterWindow.node_eq
#print axioms ClusterWindow.outside
#print axioms ClusterWindow.shift
#print axioms ClusterWindow.step_moment
#print axioms ClusterWindow.test

#print axioms PinnedTorus.secular
#print axioms PinnedTorus.gram
#print axioms PinnedTorus.recover
#print axioms PinnedTorus.adjoint
#print axioms PinnedTorus.verify
#print axioms PinnedTorus.two_dates
#print axioms PinnedTorus.growing
#print axioms PinnedTorus.tag

#print axioms TurnIndex.earlier
#print axioms TurnIndex.budget
#print axioms TurnIndex.rounds
#print axioms TurnIndex.verify
#print axioms TurnIndex.gauge
#print axioms TurnIndex.torque

#print axioms CappedDate.rates
#print axioms CappedDate.target
#print axioms CappedDate.residual
#print axioms CappedDate.verify

#print axioms PrefixInverse.ray
#print axioms PrefixInverse.budget
#print axioms PrefixInverse.project_mem
#print axioms PrefixInverse.project_dist
#print axioms PrefixInverse.recover

#print axioms ParityBlock.term
#print axioms ParityBlock.exact_model
#print axioms ParityBlock.error
#print axioms ParityBlock.linearize
#print axioms ParityBlock.low_coeff
#print axioms ClockPole.Pole.leading
#print axioms ClockPole.Pole.cleared
#print axioms ClockPole.Pole.fractions
#print axioms ClockPole.Pole.independent
#print axioms LaunchVariation.symmetric
#print axioms LaunchVariation.linear_rate
#print axioms LaunchVariation.time_tangent
#print axioms LaunchVariation.wronskian
#print axioms LaunchVariation.endpoint
#print axioms SourceMoments.plane
#print axioms SourceMoments.usable
#print axioms SourceMoments.roots
#print axioms SourceMoments.recover

section
open PhaseDrift
#print axioms similarity
#print axioms member
#print axioms Safe.drift
#print axioms Safe.sensitivity
#print axioms Safe.readout
#print axioms Safe.schedule
#print axioms Schedule.witness
#print axioms Schedule.count
#print axioms Schedule.noFixedPhase
#print axioms Rotation.safe
#print axioms Rotation.launch
#print axioms Rotation.gap

-- No summary with 2^32 possible values handles this rational family
-- to the indicated accuracy, even with arbitrary real-valued readout.
example (code : Fin (2^32+1) → Fin (2^32)) (read : Fin (2^32) → ℚ → Triple) :
    ¬ ∀ i, ∀ t : ℚ, 5832 ≤ t → t ≤ 5832*2^32 →
      dist (read (code i) t) (vel Rotation.v (Rotation.schedule.grid (2^32) i) t) <
        3/2^24/2 := by
  intro h
  have bad := Rotation.schedule.count Rotation.safe code read (by
    rw [Rotation.gap]
    simpa only [Rotation.schedule,Nat.cast_pow,Nat.cast_ofNat] using h)
  rw [Fintype.card_fin] at bad
  exact Nat.not_succ_le_self _ bad
end

section
open ReturnClock
#check Rule.Fixed.forecast
#print axioms Code.Tracks.locate
#print axioms Code.Tracks.distance
#print axioms Rule.Fixed.decode
#print axioms phaseGap
#print axioms phaseGap_iff
#print axioms residue
#print axioms Gap.noReadout
#print axioms Rule.Fixed.windowGap
#print axioms Rule.Fixed.tracks
#print axioms Rule.size
#print axioms Rule.Fixed.forecast
#print axioms Rule.covers_exists
#print axioms Rule.Fixed.cover
#print axioms Rule.Fixed.representative
#print axioms Rule.Fixed.fromPrefix

-- Period doubling: A → AB, B → AA. The terminal A at even depth
-- has duration 1, B has duration 2. Skip across 2^100 leaves.
private def periods : Code 2 := ⟨0,fun _ => 0,fun i => 1-i,#v[1,2]⟩
private def lastDate : ℚ := (4 * 2^100 - 1)/3
#guard periods.jump 100 (lastDate-1/4) (fun i u => i.val + u) == some (3/4)
#guard periods.jump 100 lastDate (fun i u => i.val + u) == some 1
#guard periods.jump 100 (lastDate+1/4) (fun _ u => u) == none
#guard periods.jump 100 1 (fun i u => 2*i.val + u) == some 1

-- Compile the radius-two windows of the same word (symbol 2 pads
-- negative indices). The final centered window is BAAAB.
private def substitution : Rule 3 :=
  ⟨fun i => if i = 2 then 2 else 0, fun i => if i = 2 then 2 else 1-i⟩
#guard substitution.query 1 100 (2,0,1) (fun z => 1 + (z 2).val)
  (fun z u => (z 0).val + 2*(z 2).val + 4*(z 4).val + u) (lastDate-1/4) == some (23/4)

-- Seven ancestor triples suffice (some repeat). Use just 14 early
-- centers and a two-letter halo; query the same remote phase.
private def early (n : ℤ) : Fin 3 :=
  if n < 0 then 2 else substitution.descend 4 0 n
private def contexts (i : Fin 14) := Rule.around 1 early i.val
#guard ∀ i : Fin 14, ∃ j : Fin 7, Rule.triple early j.val = Rule.triple early i.val
#guard substitution.query 1 100 (2,0,1)
  (Rule.lookup contexts (fun i => 1 + (early i.val).val) 1)
  (Rule.lookup contexts (fun i u => (i.val:ℚ) + u) (fun _ => 0))
  (lastDate-1/4) == some (15/4)
end

section
open Spatial.Clip
#check Flight.complete
#check hyperbolic_iff
#check AllGuard.forecast
#print axioms approx
#print axioms Band.error
#print axioms Flight.velocity_error
#print axioms Plan.exact
#print axioms Flight.variation
#print axioms Guard.sound
#print axioms Guard.query
#print axioms Guard.order_floor
#print axioms Flight.complete
#print axioms hyperbolic_iff
#print axioms AllGuard.forecast
#check ordinary_iff
#check escape_iff
#print axioms Auxiliary.Bounds.flow
#print axioms Guard.bootstrap
#print axioms Guard.exists_flight
#print axioms AllGuard.exists_global
#print axioms Flight.unique
#print axioms ordinary_iff
#print axioms escape_iff
#check Ticket.Accept.bound
#check general_prediction
#check global_iff
#print axioms Plan.velocity_eq
#print axioms Arc.reverse
#print axioms Ticket.accepts_iff
#print axioms Ticket.Accept.bound
#print axioms Guard.beyond
#print axioms open_domain
#print axioms maximal
#print axioms general_prediction
#print axioms global_iff
end

section
open Spatial.Flyby
#check Corridor.finite_query
#print axioms Corridor.solves
#print axioms Corridor.clearance
#print axioms Corridor.sufficient
#print axioms Contains.coefficients
#print axioms sample_eq
#print axioms Corridor.finite_query
#print axioms Example.every_mass
#print axioms Example.spatial
#print axioms Example.excluded
#print axioms Example.approaching
#print axioms Example.closer
#print axioms Example.farther

example : Corridor (Example.launch ![1/512,2/512,3/512] 1) 1 16 := by
  simpa using Example.admitted (m:=![1/512,2/512,3/512]) (r:=1)
    (by intro i; fin_cases i <;> norm_num) (by norm_num) (by norm_num [Fin.sum_univ_three])

example : Enough 1 16 12 1 := by
  norm_num [Enough,factor]
  rw [show 4096 = 64*64 by decide,pow_mul]
  have h : ((1023:ℝ)/1024)^64 ≤ 94/100 := by norm_num
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 64)
    (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num)
example : degree 12 1 = 1594322 := by decide
end

#check Spatial.Cert.Chain.verify
#print axioms Spatial.Cert.Chain.propagate
#print axioms Spatial.Cert.Chain.Step.Valid.advance
#print axioms Spatial.Cert.Chain.Covers.walk
#print axioms Spatial.Cert.Chain.verify
#print axioms Spatial.Cert.Chain.Mesh.horizon
#print axioms Spatial.Cert.dyadic

#check Spatial.Cert.Plan.verify
#print axioms Spatial.Cert.Data.admits
#print axioms Spatial.Cert.stable
#print axioms Spatial.Cert.Plan.Valid.weight_error
#print axioms Spatial.Cert.Plan.Valid.residual
#print axioms Spatial.Cert.Plan.Valid.trajectory
#print axioms Spatial.Cert.Plan.Valid.readout
#print axioms Spatial.Cert.Plan.verify

section
open Spatial Spatial.Slice

#check Disk.energy_path
#check AtRate.query
#print axioms Admits.disk
#print axioms Disk.of_series
#print axioms Disk.energy_path
#print axioms Disk.energy_target
#print axioms slow_clocks
#print axioms AtRate.solution
#print axioms AtRate.query
#print axioms Slice.optimized
#print axioms Slice.slow
#print axioms Slice.inward

-- One genuinely spatial motion, three choices of reference rate.
private noncomputable def tilted := launch 3 (1/100)

example : ¬ ∃ R, Admits tilted R := by
  rintro ⟨R,h⟩
  have b : AtRate tilted 1 R := ⟨one_pos,by simpa⟩
  have := (fixed_rate (d:=3) (w:=1/100) one_pos).mp ⟨R,b⟩
  norm_num at this

private theorem goodRate : AtRate tilted (3/5) (19/10) := by
  refine ⟨by norm_num,?_⟩
  constructor
  · norm_num
  · intro i; fin_cases i <;> norm_num [tilted,Input.reclock,launch]
  · norm_num [tilted,Input.reclock,launch,Fin.sum_univ_three]
  · intro i j ij
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals first
      | (use 0; norm_num [tilted,Input.reclock,launch]; done)
      | (use 1; norm_num [tilted,Input.reclock,launch])
  · intro i k; fin_cases i <;> fin_cases k <;> norm_num [tilted,Input.reclock,launch]

example {x v : Path 3} (b : Solves tilted.m (Set.Icc 0 1048575) x v)
    (hx : x 0 = tilted.p) (hv : v 0 = tilted.v) (i j : Body) :
    2*|separation (x 1048575 i) (x 1048575 j) -
      (tilted.reclock (3/5)).predict 85 (3/5*1048575) i j| ≤ 1/2^64 :=
  goodRate.query (by norm_num) b hx hv 64 21 (by norm_num) i j

example (Y : ℝ → ℂ → State) : ¬ Disk (tilted.reclock (1/1000000)) Y := by
  intro h
  have e := energy_curve 3 (1/100) (1/1000000) (s:=1/1000000) (by norm_num)
  have u := h.energy_path (r:=1/1000000) (by constructor <;> norm_num)
  unfold tilted at u
  unfold threshold at e
  linarith [Real.sqrt_nonneg 2]

-- Reversing radial expansion: high positive launch energy is insufficient.
example : 0 < (launch (-3) (1/100)).E ∧ ∀ s > 0, ∀ Y,
    ¬ Disk ((launch (-3) (1/100)).reclock s) Y := by
  constructor
  · have e := energy_curve (-3) (1/100) 1 (s:=1) (by norm_num)
    simp [threshold] at e
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · intro s hs Y
    exact Slice.inward (by norm_num) (by unfold threshold; linarith [Real.sqrt_nonneg 2]) hs Y

end

-- All three masses and all 18 Cartesian launch entries may vary.
#check Spatial.Admits.query
#print axioms Spatial.isOpen_admits
#print axioms Spatial.spatial_witness
#print axioms Spatial.Admits.solves
#print axioms Spatial.Admits.separation_bound
#print axioms Spatial.Admits.analytic
#print axioms Spatial.Admits.distance
#print axioms Spatial.Admits.query
#check Spatial.Admits.finite_query
#print axioms Spatial.Models.power
#print axioms Spatial.Admits.generated
#print axioms Spatial.Admits.length_rows
#print axioms Spatial.Admits.coefficients
#print axioms Spatial.Admits.sample_eq
#print axioms Spatial.Admits.finite_query

-- Body 2 has velocity out of the initial triangle's plane. At T=2^20−1,
-- R=8 leaves k=23, hence 87 terms for 64 bits of absolute width.
private noncomputable def launch3 : Spatial.Input :=
  ⟨![1,2,3], ![0, ![10,0,0], ![0,12,0]], ![0, ![50,0,0], ![0,60+1/20,1/20]]⟩

-- The independent launch file cmd/powercert/testdata/spatial.txt.
private def rationalLaunch : Spatial.Cert.Data :=
  ⟨20,160,![20,40,60],![0, ![200,0,0], ![0,240,0]],![0, ![1000,0,0], ![0,1201,1]]⟩

example : rationalLaunch.ok = true := by decide
example : rationalLaunch.input = launch3 ∧ rationalLaunch.R = 8 := by
  constructor
  · unfold Spatial.Cert.Data.input launch3
    congr 1
    · funext i; fin_cases i <;> norm_num [rationalLaunch]
    all_goals funext i k; fin_cases i <;> fin_cases k <;> norm_num [rationalLaunch]
  · norm_num [Spatial.Cert.Data.R,rationalLaunch]

example {x v : Path 3} (s : Solves launch3.m (Set.Icc 0 1048575) x v)
    (hx : x 0 = launch3.p) (hv : v 0 = launch3.v) (i j : Body) :
    2*|separation (x 1048575 i) (x 1048575 j)-launch3.predict 87 1048575 i j| ≤ 1/2^64 := by
  have h : Spatial.Admits launch3 8 := by
    constructor
    · norm_num
    · intro i; fin_cases i <;> norm_num [launch3]
    · norm_num [launch3,Fin.sum_univ_three]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals first | (use 0; norm_num [launch3]; done) | (use 1; norm_num [launch3])
    · intro i k; fin_cases i <;> fin_cases k <;> norm_num [launch3]
  exact h.finite_query (by norm_num) s hx hv 64 23 (by norm_num) i j

-- Run with `lake env lean Play.lean`, or step through the proof in the Lean editor.
#check lift_solution
#check momentum_derivative
#print axioms lift_solution
#print axioms momentum_derivative

-- Reconstruct a snapshot, check the exceptional case, and evolve the scalar table.
#check reconstruct_observe
#check Solves.conserved
#check Collinear.different_bends
#check Solves.table_deriv
#check distances_unique
#print axioms reconstruct_observe
#print axioms Solves.conserved
#print axioms Collinear.no_universal_bend
#print axioms Solves.halfSquare_second
#print axioms distances_unique

-- The first two bodies have different squared relative speeds, even though
-- the distances, rates, energy and momenta agree. This entry survives alignment.
open Collinear in
example : table line left 2 2 = 4 ∧ table line right 2 2 = 16 := by
  norm_num [table, relative, dot, line, left, right, Fin.sum_univ_three]

-- The two neighbors of the origin are each 5 units away.
-- Which way does body 0 accelerate along z? Indices x,y,z are 0,1,2.
noncomputable def positions : Body → Vec 3 :=
  ![![0, 0, 0], ![3, 0, 4], ![0, 4, -3]]

-- Try replacing -3 with 3. Predict the new numerator, then check it!
example : accel (fun _ => 1) positions 0 2 = 1 / 125 := by
  have h : Real.sqrt 25 = 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  norm_num [accel, positions, separation, Fin.sum_univ_three, h]

-- Clock experiments: ordering, obstruction, and the equilateral oscillator.
#check generator_clock_iff
#check Solves.no_commuting_clock
#check Solves.inverse_radius
#print axioms generator_clock_iff
#print axioms isoModes_diagonalize
#print axioms Solves.clock_system
#print axioms Solves.no_commuting_clock
#print axioms Solves.equilateral_scaled
#print axioms Solves.inverse_radius

-- Specialize the theorem to the initial data in `lake exe orbit breathing`.
-- The numerical program estimates τ; here the clock derivative is exact.
example {T : Set ℝ} {x w : Path 3} {τ : ℝ → ℝ} {t : ℝ}
    (h : Solves (fun _ => 1) T x w) (ho : IsOpen T) (hc : IsPreconnected T)
    (he : ∀ r ∈ T, Equilateral (lengths x r)) (h0 : 0 ∈ T) (ht : t ∈ T)
    (hr : radius x 0 = 1) (hv : rate x w 0 = 0) (ha : arealSq x w 0 = 4)
    (hτ : ∀ r ∈ T, HasDerivAt τ ((radius x r ^ 2)⁻¹) r) (hstart : τ 0 = 0) :
    (radius x t)⁻¹ = (3 + Real.cos (2 * τ t)) / 4 := by
  have eq := h.inverse_radius ho hc he h0 ht (by norm_num : (2 : ℝ) ≠ 0)
    (by rw [ha]; norm_num) hτ
  rw [eq, hr, hv, hstart, sub_zero, inv_one, totalMass]
  ring

-- Does lifting the state to finitely many nonlinear observables allow a single
-- linear evolution rule with a linear readout for position?
#check Koopman.no_finite_position
#check Koopman.no_fixed_matrix
#print axioms Circular.solves
#print axioms Koopman.no_finite_position
#print axioms Koopman.no_fixed_matrix

-- For example, even an exact one-second update for equal unit masses fails
-- if the feature space must contain x₁ − x₀ along the first spatial axis.
example (V : Koopman.Space) [FiniteDimensional ℝ V] (hx : Koopman.edgeX ∈ V) :
    ¬ Koopman.ShiftClosed (fun _ => 1) V 1 := by
  intro h
  exact Koopman.no_finite_position (fun _ => one_pos) (Or.inr hx)
    (Or.inr ⟨1, one_pos, h⟩) inferInstance

-- A single noncircular launch, with a direct solution in physical time.
#check Parabolic.distance_formula
#check Parabolic.no_linear_distances
#check Parabolic.no_recurrence
#check Parabolic.no_polynomial
#check Parabolic.unbounded_error
#print axioms Parabolic.solves
#print axioms Parabolic.distance_formula
#print axioms Parabolic.no_linear_distances
#print axioms Parabolic.no_recurrence
#print axioms Parabolic.no_polynomial
#print axioms Parabolic.unbounded_error

-- Even a model fitted just to this launch misses the true distance by
-- more than C at some integer time, for every proposed absolute bound C.
open Prediction in
example (g : Signal) (hg : StepModel g) (C : ℝ) :
    ∃ k : ℕ, C < |g k - radius (Parabolic.position (fun _ => 1)) k| := by
  have hm : ∀ i : Body, (0 : ℝ) < (fun _ => (1 : ℝ)) i := fun _ => one_pos
  have hp : g ∈ polynomialOutputs 1 := Algebra.subset_adjoin (Or.inl hg)
  simpa [radius, Parabolic.edge _ _ (show (0 : Body) ≠ 1 by decide)] using
    (Parabolic.unbounded_error hm one_pos hp C).1

-- Total search in physical time and a separately checkable answer.
#check Parabolic.Query.answer_correct
#check Parabolic.Query.steps_le
#print axioms Parabolic.side_unique
#print axioms Parabolic.Query.answer_correct
#print axioms Parabolic.Query.steps_le
#print axioms Parabolic.Query.verify

-- At T = -13/24 with total mass 2 we land exactly on the lower endpoint.
def backward : Parabolic.Query := ⟨3, 5, 4, 6, -13, 24, 2⟩
example : backward.DistanceIn (5/4) (6/4) ∧ backward.answer = 1 := by
  simpa using backward.verify 1 5 6 4 (by decide +kernel)
example : backward.check 0 = false := by decide +kernel
example : backward.answer = 1 := by decide +kernel

-- Exact field operations and real square roots versus certified approximation.
#check Parabolic.thirds_inputs
#check Parabolic.thirds_obstruction
#check Parabolic.odd_time
#print axioms Parabolic.thirds_inputs
#print axioms Parabolic.thirds_obstruction
#print axioms Parabolic.odd_time

example : ¬ SquareRoots.Constructible (Parabolic.side Parabolic.thirds 1) := by
  simpa using (Parabolic.odd_time (fun _ => by norm_num [Parabolic.thirds])
    Parabolic.thirds_mass 1 (by decide)).1

-- Expanding isosceles launches. The width test can fail even though
-- the analytic enclosure and the global forward solution still exist.
#check Escape.changing_shape_obstruction
#check Escape.Flight.limit_bounds
#check Escape.Flight.rational_bounds
#check Escape.Flight.log_prediction
#check Escape.Flight.jump
#print axioms Escape.changing_shape_obstruction
#print axioms Escape.drift_add
#print axioms Escape.Flight.log_prediction
#print axioms Escape.predict_exact
#print axioms Escape.Flight.jump
#print axioms Escape.Query.encloses
#print axioms Escape.Query.verify
#print axioms Escape.LogClock.initial
#print axioms Escape.LogClock.box
#print axioms Escape.LogClock.equation
#print axioms Escape.LogClock.readout_error
#print axioms Escape.Cells.Cell.sound
#print axioms Escape.Cells.Request.sample
#print axioms Escape.Cells.Request.verify
#print axioms Escape.Cells.Request.jump_limit
#check Escape.Cells.Request.verify
#print axioms Escape.Cells.Request.recover
#print axioms Escape.Cells.Request.verify_forecast
#print axioms Escape.Cells.Request.forecast_limit
#print axioms Escape.Flight.fixed_coefficients
#check Escape.Cells.Request.recover

-- At full coupling, the series centered at zero is inside its disk.
open Escape.Coupling in
example : HasSum (fun n => coeff speed n) (speed 1) := by
  simpa using (scattering_series (z:=1) (by norm_num [D, Metric.mem_ball])).1

#check Escape.Coupling.direct
#check Escape.Coupling.scattering_error
#print axioms Escape.Coupling.scattering
#print axioms Escape.Coupling.scattering_series
#print axioms Escape.Coupling.scattering_error
#print axioms Escape.Coupling.recover_speed
#print axioms Escape.Coupling.recover_offset
#print axioms Escape.Coupling.direct
#print axioms Escape.Coupling.launch_query
#print axioms Escape.Coupling.first_impulse

-- Moving both launch speeds and the coupling makes every order finite
-- over the subfield generated by √2. At the endpoint we recover TB-23.
open Escape.Coupling.Deform in
example (n : ℕ) : Rows 0 n (term xAxis n) := finite_rows _ _ (all_orders n).1
#check Escape.Coupling.Deform.distance
#check Escape.Coupling.Deform.algebraic_scattering
#print axioms Escape.Coupling.Deform.expansion
#print axioms Escape.Coupling.Deform.predict
#print axioms Escape.Coupling.Deform.distance
#print axioms Escape.Coupling.Deform.query
set_option exponentiation.threshold 464 in
example : 320 * 2^(120+64) * 3^464 ≤ (4:ℕ)^464 ∧
    320 * 2^(120+64) * 3^463 > (4:ℕ)^463 := by decide
#print axioms Escape.Coupling.Deform.scattering_sums
#print axioms Escape.Coupling.Deform.scattering_tail
#print axioms Escape.Coupling.Deform.algebraic_scattering
#print axioms Escape.Coupling.Deform.Grid.no_wrap
#print axioms Escape.Coupling.Deform.Grid.product
#check Escape.Power.Proposal.verify
#print axioms Escape.Power.stable
#print axioms Escape.Power.Proposal.distance
#print axioms Escape.Power.log_bound
#print axioms Escape.Power.Proposal.verify
#check Escape.Power.Proposal.verify_speeds
#print axioms Escape.Power.Proposal.trajectory
#print axioms Escape.Power.Proposal.verify_speeds
#print axioms Escape.Power.Proposal.horizon

-- A deliberately crude first cell, reduced in the kernel. Straight lines
-- and a zero inverse-length approximation have unit residual; one less
-- unit of defect allowance must fail even with the same endpoints.
namespace FirstCell
open Escape.Cells
def trial : Cell := ⟨1,0,0,37,16,[16,3],[16,7],[0]⟩
example (f : Escape.Flight 1) : (trial.next (initial 1)).Covers 16 f :=
  trial.sound 16 (by decide) (initial_covers 1 f) (by decide +kernel)
example : ({ trial with d := 15 } : Cell).check 16 (initial 1) = false := by decide +kernel
end FirstCell

def expanding : Escape.Query := ⟨1, 16, 1, 1, 3⟩
example : expanding.Encloses (252/32) (256/32) := by
  simpa using (expanding.verify 252 256 32 (by decide +kernel)).1
example : expanding.check 253 256 32 = false := by decide +kernel
example : (Escape.Query.mk 1 1 1 1 0).check 24 32 4 = false := by decide +kernel

-- A conditional long jump for unit masses. The three certified measurements
-- are hypotheses; this example checks the error propagation, not their cost.
open Escape in
example (f : Flight 1) (x y z : ℝ)
    (hx : |x - f.base (2^200-1)| ≤ 1/2^180)
    (hy : |y - f.base (2^300-1)| ≤ 1/2^180)
    (hz : |z - f.base (2^400-1)| ≤ 1/2^180) :
    |predict (2^100) x y z - f.base (2^500-1)| ≤ 1/2^66 := by
  have step (n : ℕ) : stretch (2^100) (2^n-1) = 2^(100+n)-1 := by
    rw [stretch, add_sub_cancel, pow_add]
  have e₁ : stretch (2^100) (2^200-1) = 2^300-1 := step 200
  have e₂ : stretch (2^100) (2^300-1) = 2^400-1 := step 300
  have e₃ : stretch (2^100) (2^400-1) = 2^500-1 := step 400
  have h := f.jump one_pos le_rfl (by norm_num : (1 : ℝ) ≤ 2^100) (by norm_num)
    hx (y := y) (z := z) (by rw [e₁]; exact hy) (by rw [e₁, e₂]; exact hz)
  rw [e₁, e₂, e₃, add_sub_cancel, Real.log_pow] at h
  apply h.trans
  norm_num
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
