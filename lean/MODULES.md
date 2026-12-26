# Modules

## CVNet

Training rules and the class of problems; bounds along training trajectories; normal approximation; reading the covariance from recorded runs (one pass, two folds, unbounded losses); transformers; AdamW and other smooth optimizers; random seeds; loss tables of learners that see only second moments; what cannot be estimated without bias from the data of one run.

| module | content |
|---|---|
| `CVNet.AdamVariants` | Other members of the Adam family |
| `CVNet.AdamW` | AdamW is a smooth optimizer |
| `CVNet.AdamWBars` | Error bars for models trained with AdamW |
| `CVNet.AdamWRecipe` | AdamW as it is used: size of the damping, warm-up with linear decay, clipping of the gradient norm |
| `CVNet.AnyLearner.ApproximateReading` | Coverage when the variance estimate is replaced by an approximate reading |
| `CVNet.AnyLearner.Comparison` | Two comparisons, and the mean squared error of `V̂` |
| `CVNet.AnyLearner.DeletedVariance` | The variance estimate with one point removed |
| `CVNet.AnyLearner.Example` | The interface is satisfied by a learner that learns |
| `CVNet.AnyLearner.FoldAverage` | Replacing the held-out points of one fold |
| `CVNet.AnyLearner.Interface` | The interface: two tables of deletion differences with bounded operator norm |
| `CVNet.AnyLearner.Main` | Intervals for the cross-validated error of an arbitrary learner |
| `CVNet.AnyLearner.MeanSquare` | Mean squared error of the variance estimate |
| `CVNet.AnyLearner.NewPoint` | Consequences of the interface at a new point |
| `CVNet.AnyLearner.OfPointwise` | Pointwise bounds give the interface |
| `CVNet.AnyLearner.PointwiseStable` | Learners whose deletion differences are of order `1 / n` |
| `CVNet.AnyLearner.QuadraticStability` | Stability of bounded quadratic forms, by duality |
| `CVNet.AnyLearner.Restate` | The coverage theorem with every definition written out |
| `CVNet.AnyLearner.SampledMain` | Intervals that read the correction from sampled sources, for an arbitrary learner |
| `CVNet.AnyLearner.SampledSources` | The quadratic form read from sampled sources, with or without random signs |
| `CVNet.AnyLearner.SampledTables` | Conditional variance of one reading on the good event |
| `CVNet.AnyLearner.SmoothTraining` | Any smooth model trained by finitely many large-batch steps |
| `CVNet.AnyLearner.SteinKernel` | The Stein factor concentrates |
| `CVNet.AnyLearner.Studentized.Conditional` | The Stein functional of the studentized sum, conditionally on the sample |
| `CVNet.AnyLearner.Studentized.ConditionalMean` | Averaging over the added randomness, for a fixed sample in the good event |
| `CVNet.AnyLearner.Studentized.CoverageTransfer` | From the distribution function of the studentized sum to the coverage of the interval |
| `CVNet.AnyLearner.Studentized.Defs` | Leave-one-out structure of a statistic and of a variance estimator |
| `CVNet.AnyLearner.Studentized.IndependentObservations` | Independent observations with different laws |
| `CVNet.AnyLearner.Studentized.IndependentTerms` | The hypotheses are satisfiable: sums of independent bounded terms |
| `CVNet.AnyLearner.Studentized.InverseRoot` | The factor `1 / √(max u (c/2))`: expansion at `S ≥ c` |
| `CVNet.AnyLearner.Studentized.Main` | Normal approximation with rate for a studentized sum, and coverage of the interval |
| `CVNet.AnyLearner.Studentized.Moments` | Conditional second moments of the variance estimator given the sample |
| `CVNet.AnyLearner.Studentized.Pointwise` | Pointwise expansions of the Stein solution along the leave-one-out differences |
| `CVNet.AnyLearner.Studentized.RateAlgebra` | Collecting the error terms of the studentized sum |
| `CVNet.AnyLearner.Studentized.SeparateRadii` | The normal approximation of the sum with two separate radii |
| `CVNet.AnyLearner.Studentized.SeparateRadiiMain` | Normal approximation and coverage with separate radii |
| `CVNet.AnyLearner.Studentized.SeparateRadiiMean` | The Stein functional of the studentized sum with separate radii |
| `CVNet.AnyLearner.Studentized.SteinMean` | The mean of the Stein functional of the studentized sum |
| `CVNet.AnyLearner.Studentized.SteinModulus` | Stein's equation for the smoothed indicator: modulus of continuity of the derivative |
| `CVNet.AnyLearner.Studentized.SumNormal` | Normal approximation of the sum, with rate |
| `CVNet.AnyLearner.Studentized.SumRate` | The rate for the sum itself |
| `CVNet.AnyLearner.Tails` | The event on which one observation moves the statistic little |
| `CVNet.Axioms` | Axioms used by the theorems on networks |
| `CVNet.Bagging.Bootstrap` | Bootstrap draws |
| `CVNet.Bagging.CenteringBias` | The bias of the variance estimate, for every learner |
| `CVNet.Bagging.DominatedLimit` | Limits under a dominating function |
| `CVNet.Bagging.Forest` | Bagged learners: deletion by dropping trees |
| `CVNet.Bagging.ForestBias` | The bias of the variance estimate of a forest |
| `CVNet.Bagging.ForestExamples` | Random forests with standard scores |
| `CVNet.Bagging.ForestRate` | The rate of the bias for every drawing scheme |
| `CVNet.Bagging.KeptMean` | The average of the kept trees about its conditional mean |
| `CVNet.Bagging.RandomCount` | Averages over the trees that avoid a point |
| `CVNet.Bagging.RandomForest` | Error bars of a random forest from its stored trees |
| `CVNet.Bagging.RegressionForest` | Regression forests with unbounded labels |
| `CVNet.Bagging.ScoreExamples` | Scores that satisfy the expansion |
| `CVNet.Bagging.SeedAverage` | Randomised learners: the bias depends on the averaged table only |
| `CVNet.Bagging.SmoothScore` | Smooth scores: the energy of the averaged table is bounded |
| `CVNet.Bagging.SquareIntegrable` | Square integrable losses |
| `CVNet.Bagging.Subsample` | Draws without replacement |
| `CVNet.Base` | Definitions and interfaces for error bars from cross-validation |
| `CVNet.BertMini` | BERT-Mini, fine-tuning of all parameters |
| `CVNet.BertMiniAdamW` | BERT-Mini, fine-tuning of all parameters with AdamW |
| `CVNet.BertMiniAdamWData` | In the BERT-Mini example the trained model depends on the data |
| `CVNet.BertMiniAdamWExample` | The hypotheses of the BERT-Mini theorem are satisfiable, with a positive learning rate |
| `CVNet.BertWitness` | The hypotheses of the BERT-Mini theorem are satisfiable, by training runs with non-zero step sizes |
| `CVNet.BiasOnly` | Training runs that satisfy the hypotheses: only the output bias moves |
| `CVNet.Checkpoints` | Several checkpoints of one training run |
| `CVNet.ClockLoss` | A sum of losses weighted with the coordinates of a second parameter group |
| `CVNet.Comb` | Combinatorics of sources and signs |
| `CVNet.Compare.Blocks` | The space of several copies of the parameters |
| `CVNet.Compare.Corollaries` | Comparing two training runs |
| `CVNet.Compare.Example` | The comparison of two training rules has instances |
| `CVNet.Compare.Pair` | Two training runs side by side |
| `CVNet.Compare.PairHyp` | Two training runs side by side satisfy the hypotheses |
| `CVNet.Compare.Restate` | Four statements restated and derived from the theorems |
| `CVNet.Conds` | All conditions of the stability interface |
| `CVNet.Conds.Basic` | `K`-fold procedures: boundedness, measurability, invariance under replacing a point |
| `CVNet.Conds.Directions` | Directions given by the centred losses at a fixed test point |
| `CVNet.Conds.GroupedFirst` | Grouped first-order bound for the centred loss at the test point |
| `CVNet.Conds.GroupedSecond` | Grouped second-order bound for the centred loss at the test point |
| `CVNet.Conds.HeldOutPoint` | Pointwise bounds at the test point, maximised over deletions |
| `CVNet.Conds.PartA` | Four further conditions of the stability interface |
| `CVNet.Conds.PartB` | The remaining condition of the stability interface |
| `CVNet.DataMoments.Directional` | Moments of the readout in a fixed direction |
| `CVNet.DataMoments.EpsilonNet` | Separated sets in balls and exponential moments of the operator norm |
| `CVNet.DataMoments.OperatorMoments` | Moments of the operator norm of the data matrix |
| `CVNet.DataMoments.OperatorNorm` | The operator norm of the data matrix controls the readout norm |
| `CVNet.DataMoments.Readout` | Readout norm and moments in a single direction |
| `CVNet.DataMoments.StackMeasurable` | Measurability and upper bounds for the readout norm |
| `CVNet.DeletionRefit` | What a deletion refit is |
| `CVNet.DeployedFixed` | The single-sample moment condition: automatic for a fixed population, and an example |
| `CVNet.DeployedGap` | The risk of the deployed model against the average risk of the fold models |
| `CVNet.DeployedMeas` | Measurability of the deployed model and of its risk |
| `CVNet.DeployedModel` | The deployed model: the same training rule, run once on all `K b` points |
| `CVNet.DeployedPath` | The deployed run against the fold runs, sample by sample (no probability) |
| `CVNet.Design.Averages` | Averages over designs of sources and over signs |
| `CVNet.Design.Frobenius` | Frobenius norms through Gram matrices on the side of the readouts |
| `CVNet.Design.FrobeniusBound` | Bound for the Frobenius norm of the squared table |
| `CVNet.Design.OneFold` | Sampling without replacement inside one fold |
| `CVNet.Design.SignMoments` | Fourth mixed moments of signs and variance of quadratic forms |
| `CVNet.Design.SignVariance` | Variance of the quadratic form in the signs |
| `CVNet.Design.SourceVariance` | Independent designs in different folds |
| `CVNet.Design.Unbiased` | The subtracted terms are the means |
| `CVNet.Dom` | Problem instances and the relation `Dom` (`X ≺ n^a`), with its rules |
| `CVNet.Estimable.Boundary` | Which cross-model covariances can be estimated without bias |
| `CVNet.Estimable.ClassicalTarget` | The variance of the cross-validation estimate around its mean is much further away |
| `CVNet.Estimable.Combination` | Combinations of covariances do not help |
| `CVNet.Estimable.GradientTraining` | Full-batch gradient training is a symmetric learner |
| `CVNet.Estimable.KFold` | `K`-fold cross-validation is two observations short |
| `CVNet.Estimable.Learner` | Symmetric learners, and the covariance of two models at each other's training points |
| `CVNet.Estimable.Main` | The boundary of unbiased estimation from one run of `K`-fold cross-validation |
| `CVNet.Estimable.RandomOrder` | Training that goes through the data in a uniformly random order |
| `CVNet.Estimable.RandomTraining` | Randomised training |
| `CVNet.Estimable.Trace` | The deletion reading sits exactly on the boundary |
| `CVNet.Estimable.Variance` | The variance estimate and the variance itself |
| `CVNet.FineTuningRecipe` | Fine-tuning as it is run: AdamW, clipping, random initial parameters, random batches, random noise in the training passes |
| `CVNet.FineTuningRecipeExample` | The hypotheses of the theorem on the full fine-tuning recipe are satisfiable |
| `CVNet.FoldMeans.CheckpointBound` | Length lower bound when every checkpoint is kept |
| `CVNet.FoldMeans.Checkpoints` | All checkpoints of a run, Gaussian rows |
| `CVNet.FoldMeans.CommonKernel` | One conditional law for all populations and learners |
| `CVNet.FoldMeans.ErrorCounts` | 0–1 losses: the table carries only the `K` error counts |
| `CVNet.FoldMeans.ErrorRateBound` | Finite-sample length bound for error rates |
| `CVNet.FoldMeans.GaussianMain` | Statements for i.i.d. rows |
| `CVNet.FoldMeans.GaussianRows` | i.i.d. Gaussian rows are invariant under foldwise rotations |
| `CVNet.FoldMeans.GramMatrices` | Keeping every checkpoint: the tables carry only `K` Gram matrices |
| `CVNet.FoldMeans.LengthBound` | From the loss table to a length lower bound, for every sample size |
| `CVNet.FoldMeans.LossTable` | A second-moment learner's loss table carries only its `K` fold means |
| `CVNet.FoldMeans.Rotations` | Rotation invariance ⇒ resampling |
| `CVNet.FoldMeans.Statements` | Statements in explicit fold-mean notation |
| `CVNet.GradientClipping` | Momentum SGD, and clipping of the global gradient norm |
| `CVNet.Group` | Grouped bounds along the training trajectory |
| `CVNet.Group.L2Norm` | `ℓ²` norms of finite families and duality for adjoints |
| `CVNet.Group.Orders` | Rules for orders used in the grouped bounds |
| `CVNet.Group.Residuals` | Grouped residual vectors: `ℓ²` estimates of first and second order |
| `CVNet.Group.ResidualsTwo` | Grouped residual vectors of second order: `ℓ²` bounds over two indices |
| `CVNet.Group.Taylor` | Mean value estimates on balls for `C³` functions |
| `CVNet.HistoryOptimizer` | Update rules that see the whole past |
| `CVNet.InfluenceMoment` | Moments of the first-order influence of one sample and of the second-order error |
| `CVNet.Interval` | The coverage event as a studentized interval |
| `CVNet.LinearGaussian` | The linear Gaussian learner: the between-fold correction is a constant, `K/(K-1)` |
| `CVNet.Main` | Main theorem: error bars for trained networks, with deletion and retraining |
| `CVNet.MeasurableBars` | Every event in the conclusions is measurable and every integrand is integrable |
| `CVNet.Multistep.Defs` | Linear multistep methods as instances of the general training rule |
| `CVNet.Multistep.Hyp` | Linear multistep methods satisfy the hypotheses |
| `CVNet.Multistep.Main` | Main theorem for linear multistep methods |
| `CVNet.Multistep.Switch` | Smooth switches for the clock coordinate |
| `CVNet.Multistep.Unroll` | Unrolling momentum, learning-rate schedules and weight decay |
| `CVNet.Muon` | Orthogonalized momentum updates (Muon) are smooth optimizers |
| `CVNet.NetData` | Sub-Gaussian features: moments |
| `CVNet.NetDef` | Networks with `tanh` units: definitions |
| `CVNet.NetMain` | The main theorems for `tanh` networks |
| `CVNet.NetSmooth` | `tanh` networks: smoothness and polynomial growth |
| `CVNet.NoiseReduction` | Training with noise in the loss is training with a clock |
| `CVNet.NoisyTrainingBars` | Error bars for training with dropout or random augmentation, with any smooth optimizer |
| `CVNet.Nondeg.Adjoint` | Adjoint of the readout and normalised operator norm of the data |
| `CVNet.Nondeg.AxiomCheck` | Axioms used by the results on positive variance |
| `CVNet.Nondeg.BeatsChance` | Training that beats chance |
| `CVNet.Nondeg.BrierUpper` | Upper bound for the Brier risk of a network when one class dominates |
| `CVNet.Nondeg.Chance` | Better than chance implies non-degeneracy |
| `CVNet.Nondeg.Example` | Ingredients of a concrete example: noisy labels from an arbitrary teacher |
| `CVNet.Nondeg.GaussianFeatures` | Gaussian features are sub-Gaussian in every direction |
| `CVNet.Nondeg.GradientBound` | Bound for a gradient step |
| `CVNet.Nondeg.GradientUpper` | Deterministic bound for the upper-layer part of a gradient step |
| `CVNet.Nondeg.Hajek` | A first-order lower bound for the true variance |
| `CVNet.Nondeg.LabelNoise` | Label noise and a lower bound for the true variance |
| `CVNet.Nondeg.Lipschitz` | Lipschitz bounds for `tanh` networks as functions of the readout |
| `CVNet.Nondeg.Nonvacuous` | The premises can be satisfied |
| `CVNet.Nondeg.OpenClass` | An open set of initial values with non-degenerate training |
| `CVNet.Nondeg.OpenClassScore` | Training in the open set is training with small steps |
| `CVNet.Nondeg.PredictionDrift` | Training with small steps: deviation of the averaged predictions |
| `CVNet.Nondeg.PredictionDriftMean` | Mean of the normalised operator norm of the data |
| `CVNet.Nondeg.PredictionDriftPoint` | Training with small steps: deviation of the predictions |
| `CVNet.Nondeg.PredictionFixed` | Predicted probabilities of a network with fixed parameters |
| `CVNet.Nondeg.PredictionJoint` | Joint measurability of predicted probabilities |
| `CVNet.Nondeg.SmallStep` | Training with small steps is non-degenerate |
| `CVNet.Nondeg.SmallStepTraj` | Trajectory bounds for training with small steps |
| `CVNet.Nondeg.TanhCorollary` | Error bars for `tanh` networks under elementary conditions |
| `CVNet.Nondeg.TanhVariance` | Non-degeneracy conditions for `tanh` networks |
| `CVNet.NonemptyClass` | A non-degenerate instance for all structural constants and sample sizes |
| `CVNet.NormalApprox.CharToCdf` | Closeness of characteristic functions implies uniform closeness of distribution functions |
| `CVNet.NormalApprox.Conditional` | Mean squared error of the Stein factor |
| `CVNet.NormalApprox.Coupling` | The Stein coupling |
| `CVNet.NormalApprox.Defs` | The statistic, its summands and the Stein factor |
| `CVNet.NormalApprox.Orthogonal` | Bounded measurable functions and the orthogonality identity |
| `CVNet.NormalApprox.SteinToChar` | From a Stein identity to the characteristic function of the standard normal |
| `CVNet.NormalApprox.Sums` | Sums over kept points |
| `CVNet.NormalApprox.TermOne` | The Stein factor: empirical second moment against conditional variance |
| `CVNet.NormalApprox.TermThree` | The Stein factor: cross term against the quadratic form |
| `CVNet.OptimizerBars` | Error bars for `K`-fold cross-validation of models trained by any smooth optimizer |
| `CVNet.OptimizerRegister` | Training with a smooth optimizer is a linear history method on the register of gradients |
| `CVNet.OptimizerTheorems` | Error bars for cross-validation of models trained with AdamW and other smooth optimizers: list of the theorems |
| `CVNet.PairMoment` | Second moment of a product of two independent centred sums, free of dimension |
| `CVNet.ParameterGroups` | Parameter groups |
| `CVNet.PooledDamping` | AdamW with a damping of the size of the gradients |
| `CVNet.PooledDampingExample` | An example for AdamW with the damping `a² · mean v̂ + ε²`, no hypothesis left |
| `CVNet.PooledReading.AllMoments` | Integrability of moments of all orders |
| `CVNet.PooledReading.Averages` | Finite averages: linearity, monotonicity, exchange with integrals |
| `CVNet.PooledReading.LinearError` | The linearisation error of the correction |
| `CVNet.PooledReading.SignError` | The error from the signs |
| `CVNet.PooledReading.SourceError` | The error from sampling the sources |
| `CVNet.Qwen3AdamW` | Qwen3-0.6B with LoRA, trained with AdamW |
| `CVNet.Qwen3Base` | Qwen3-0.6B with LoRA: the shape of the released model in the type |
| `CVNet.QwenWitness` | The hypotheses of the Qwen3-0.6B theorem are satisfiable |
| `CVNet.ReadTable.Gram` | Gram bounds on the side of the readouts |
| `CVNet.ReadTable.Index` | Index sets for a design of sources |
| `CVNet.ReadTable.Measurable` | The difference table is measurable |
| `CVNet.ReadTable.PairError` | Entrywise linearisation error |
| `CVNet.ReadTan` | The table read from tangents against the table of deletions |
| `CVNet.Reading.AsTable` | Reading theorems in terms of procedure, sample law and table |
| `CVNet.Reading.Assemble` | Foldwise reading: from the error of the correction to coverage |
| `CVNet.Reading.Baseline` | Foldwise reading: a first rate, and the statistical term |
| `CVNet.Reading.BiasL1` | Foldwise reading: the bias of the correction |
| `CVNet.Reading.BiasTable` | Foldwise reading: averaged table against table of deletions |
| `CVNet.Reading.CenteredTable` | Foldwise reading: measurability, integrability and bounds for the centred table |
| `CVNet.Reading.Defs` | Foldwise reading from a single training pass: the estimators |
| `CVNet.Reading.DesignVariance` | Foldwise reading: variance over the design of sources |
| `CVNet.Reading.DropSample` | Foldwise reading: setting the weight of one sample to zero |
| `CVNet.Reading.History` | General linear history updates: definitions |
| `CVNet.Reading.HistoryGD` | General linear history updates: momentum, a non-degenerate instance, integrability |
| `CVNet.Reading.HistoryMain` | Main theorem for general linear history updates |
| `CVNet.Reading.HistoryPasses` | General linear history updates: one tangent pass and one adjoint pass per ordered fold pair |
| `CVNet.Reading.HistoryRefit` | General linear history updates: the estimate with deletion and retraining |
| `CVNet.Reading.HistorySeed` | General linear history updates: random initial values, batches and schedules |
| `CVNet.Reading.Increment` | Foldwise reading: adding one source |
| `CVNet.Reading.IncrementOrder` | Foldwise reading: mean square of the increment for one source |
| `CVNet.Reading.Main` | Main theorem for the foldwise reading |
| `CVNet.Reading.MeanTable` | Foldwise reading: the table averaged over the design of sources |
| `CVNet.Reading.MultistepTangent` | Tangent readings of a linear multistep method and of its embedding |
| `CVNet.Reading.OneSign` | One sign per source, shared by all fold pairs |
| `CVNet.Reading.Passes` | Computing the foldwise reading with one forward and one backward pass per fold pair |
| `CVNet.Reading.Rademacher` | The estimator with random signs |
| `CVNet.Reading.RademacherCorollaries` | One sign per source: random seeds and `tanh` networks |
| `CVNet.Reading.Rates` | Foldwise reading: main theorem with rate `h/n + h^{-1/2} + n^{-1/2}` |
| `CVNet.Reading.Readout` | The error of the correction itself |
| `CVNet.Reading.Restate` | Explicit formulas checked against the definitions |
| `CVNet.Reading.RowBound` | Foldwise reading: operator bound on the side of the readouts |
| `CVNet.Reading.SignError` | Foldwise reading: the error from the signs |
| `CVNet.Reading.SignUnbiased` | Conditional mean over the signs |
| `CVNet.Reading.SubsetVariance` | A variance inequality for uniform subsets |
| `CVNet.Reading.TangentElsewhere` | Foldwise reading: tangents read at other samples |
| `CVNet.Reading.TangentStability` | Foldwise reading: identities and stability of the tangent trajectory |
| `CVNet.Reading.Tanh` | Foldwise reading for `tanh` networks |
| `CVNet.Reading.TanhCorollaries` | Foldwise reading for `tanh` networks: coverage under elementary conditions |
| `CVNet.Reading.TanhGD` | Foldwise reading for a concrete training run |
| `CVNet.Reading.TanhHistory` | General linear history updates for `tanh` networks |
| `CVNet.Reading.TanhReadout` | Rates for `tanh` networks |
| `CVNet.Reading.WeightedAverage` | Weighted averages preserve bounds in the sense of `Dom` |
| `CVNet.Reading.WellDefined` | Integrals, probabilities and averages in the main theorem are genuine |
| `CVNet.ReleasedModelRecipes` | BERT-Mini and Qwen3-0.6B with LoRA, fine-tuned with AdamW, clipping, dropout, random initial parameters and random batches |
| `CVNet.RunRecursion` | The training recursion: linearity of one step, sizes, a discrete Gronwall inequality |
| `CVNet.SampleGrowth` | One sample: growth, Taylor remainders, population averages |
| `CVNet.Score` | Grouped expansion of the evaluation score |
| `CVNet.Score.Defs` | Definitions for the evaluation score |
| `CVNet.Score.FinalLoss` | Pointwise and grouped expansions of the loss after the last step |
| `CVNet.Score.GroupedCore` | Deterministic core of the grouped bound for the quadratic form |
| `CVNet.Score.GroupedQ` | The quadratic-form condition of the stability interface |
| `CVNet.Score.IntegralBounds` | Bookkeeping for upper bounds of integrals over a new point |
| `CVNet.Score.MaxMoments` | Maxima over the end of the trajectory |
| `CVNet.Score.NewPoint` | Integration over a new point |
| `CVNet.Score.RiskDeterministic` | Grouped bounds for risks and conditional variances of the folds |
| `CVNet.Score.RiskOrders` | Grouped bounds of first and second order for the risks |
| `CVNet.Score.SampleLaw` | Measurability and integrability under the law of the sample |
| `CVNet.Score.Tools` | Tools that do not depend on the network: `ℓ²` sums, integrable moments, Cauchy–Schwarz |
| `CVNet.Score.Variance` | The variance condition of the stability interface |
| `CVNet.SeedAdamW` | Fine-tuning with AdamW, initial parameters and batches drawn at random |
| `CVNet.SeedAverage` | Averaging over a random initialisation and random batches |
| `CVNet.SeedMain` | The main theorem for a random seed, without a measurability assumption on the training run |
| `CVNet.SeedMeasurable` | Joint measurability of training in the seed and the data |
| `CVNet.SeedNetworks` | Tanh networks trained by mini-batch SGD with random initial values and random batches |
| `CVNet.SeedOptimizer` | Any smooth optimizer, with initial parameters and batches drawn at random |
| `CVNet.SeedReleased` | Qwen3-0.6B with LoRA and BERT-Mini with full fine-tuning, initial values and batches drawn at random |
| `CVNet.SeedTransformer` | Fine-tuning a Transformer with random initial values and random batches |
| `CVNet.SgdBatches` | Mini-batches that consist of training points, and the training step written out |
| `CVNet.SmallSteps` | Small learning rates: the trained model stays near the initial one, uniformly in the data |
| `CVNet.SmoothOptimizer` | `K`-fold training with an arbitrary smooth optimizer: definitions, and the reduction to a linear history method |
| `CVNet.SourceWindow` | The window of source counts is nonempty |
| `CVNet.StableTraining.BoundedDerivatives` | Functions with bounded derivatives up to order three |
| `CVNet.StableTraining.BoundedTime` | Bounded learning time: no convexity is needed |
| `CVNet.StableTraining.ConvexTraining` | Convex losses with weight decay: the amplification is bounded automatically |
| `CVNet.StableTraining.DecayEnvelope` | Convex training losses with weight decay contract, whatever the number of steps |
| `CVNet.StableTraining.DeletionTables` | Stable training gives the deletion inequalities |
| `CVNet.StableTraining.FoldRuns` | The runs of one fold as a run family |
| `CVNet.StableTraining.GroupedDeletion` | Weighted sums of deletion effects |
| `CVNet.StableTraining.GroupedPairs` | Weighted sums of second-order deletion effects |
| `CVNet.StableTraining.GroupedTangent` | Leaving all sources out of the linearisation at once |
| `CVNet.StableTraining.HeldOutFirst` | First-order deletion differences of the held-out losses |
| `CVNet.StableTraining.HeldOutSecond` | Second-order deletion differences of the held-out losses |
| `CVNet.StableTraining.LogisticHead` | Ridge-penalised logistic regression on frozen features: the training rule |
| `CVNet.StableTraining.LogisticHeadInterval` | Example: ridge-penalised logistic regression on frozen Gaussian features |
| `CVNet.StableTraining.LogisticHeadVariance` | A lower bound for the true variance: symmetric features, noisy labels, unequal costs |
| `CVNet.StableTraining.OneDeletion` | The effect of deleting one training point |
| `CVNet.StableTraining.OperatorMeasurable` | Measurability of data-dependent linear operators, applied to vectors |
| `CVNet.StableTraining.PairDeletion` | The second-order effect of deleting two training points |
| `CVNet.StableTraining.PairSources` | Source terms of the grouped second-order recursion |
| `CVNet.StableTraining.ReadingTails` | Readings of directions that do not depend on the sample being read |
| `CVNet.StableTraining.RidgeHead` | A convex head with a ridge penalty: intervals without retraining |
| `CVNet.StableTraining.RunFamily` | Runs with deleted points: abstract form, linearisation and variation of constants |
| `CVNet.StableTraining.RunMeasurable` | Runs and transitions: measurability, and which samples they read |
| `CVNet.StableTraining.SignedReading` | Readings with random signs |
| `CVNet.StableTraining.SoftmaxDerivatives` | Softmax: bounded derivatives, gradient of the cross-entropy, convexity |
| `CVNet.StableTraining.SoftmaxHead` | Example: ridge-penalised softmax regression with several classes, for every law with sub-Gaussian features |
| `CVNet.StableTraining.StableRun` | Gradient training with a bounded amplification: definitions |
| `CVNet.StableTraining.StableTrainingCorollaries` | Stable training: the interval itself, the normal limit, and sampled sources |
| `CVNet.StableTraining.StableTrainingInterval` | Stable training is enough, for any number of steps |
| `CVNet.StableTraining.StableTrainingWidth` | Stable training: the intervals have the right width |
| `CVNet.StableTraining.SubGaussianFeatures` | Sub-Gaussian features: directional tails and the operator norm of the data matrix |
| `CVNet.StableTraining.TameReadings` | The conditions on the data set hold with high probability |
| `CVNet.StableTraining.TangentDeviation` | The effect of one deletion, read off the run on all training points |
| `CVNet.StableTraining.TangentInterval` | Stable training is enough without retraining |
| `CVNet.StableTraining.TangentTable` | The deletion table read off the stored training runs |
| `CVNet.StableTraining.TrainingJacobian` | The transition operators are Jacobians of the training map |
| `CVNet.StableTraining.TwoLayerNetwork` | Two-layer `tanh` networks with all weights trained: definitions and smoothness |
| `CVNet.StableTraining.TwoLayerNetworkInterval` | Example: two-layer `tanh` networks with all weights trained, for any number of steps |
| `CVNet.StableTraining.TwoLayerNetworkRun` | Two-layer `tanh` networks: the cutoff does not change the run |
| `CVNet.StableTraining.TwoPassExamples` | Two linear passes per fold: training rules that qualify, and one round of sampling |
| `CVNet.StableTraining.TwoPassInterval` | Two linear passes per fold are enough, for any number of training steps |
| `CVNet.StableTraining.TwoPassRates` | Two linear passes per fold: choices of the number of rounds and sources |
| `CVNet.StableTraining.TwoPassReading` | Two linear passes per fold |
| `CVNet.StableTraining.TwoPassWidth` | Two linear passes per fold give intervals of the right width |
| `CVNet.StatBase` | Basic facts about `K`-fold procedures |
| `CVNet.StatC` | Normal approximation and coverage |
| `CVNet.StatD` | Three additions to the statistical part |
| `CVNet.StatV` | Consistency of the variance estimate |
| `CVNet.Step` | Deterministic inequalities for one training step |
| `CVNet.TanDom` | Bounds for the tangent trajectory |
| `CVNet.Tangent.Adjoint` | One backward pass for a group of readout directions |
| `CVNet.Tangent.Grouped` | Linearity of the tangent trajectory in the forcing |
| `CVNet.Tangent.LinearizationError` | One step of the normalised linearisation error |
| `CVNet.Tangent.Measurable` | The tangent trajectory is measurable and does not read the test fold |
| `CVNet.Tangent.OneStep` | One step of the tangent trajectory and of the linearisation error |
| `CVNet.TemperateFamilies` | Families of smooth functions whose derivatives grow polynomially, uniformly over the family: closure properties |
| `CVNet.TemperateGrowth` | Smooth functions of temperate growth |
| `CVNet.TraceDef` | Definitions for reading the correction from a single training pass |
| `CVNet.TraceMain` | Main theorem: error bars read from a single training pass |
| `CVNet.TrainingNoise` | Noise in the training loss: dropout and random augmentation |
| `CVNet.Traj` | Pointwise bounds along the training trajectory |
| `CVNet.Traj.CardBounds` | Algebra of deletion differences |
| `CVNet.Traj.DeletionLinear` | Linear recursions for deletion differences |
| `CVNet.Traj.FamilyMoments` | Moments of even order for a family of directions |
| `CVNet.Traj.FirstBound` | Pointwise bound for single deletions from the inductive bounds |
| `CVNet.Traj.Induction` | Simultaneous induction for the pointwise bounds along the trajectory |
| `CVNet.Traj.InductionFirst` | Induction step for single deletions |
| `CVNet.Traj.InductionSecond` | Induction step for double deletions |
| `CVNet.Traj.Measurable` | The training trajectory reads only the points that are kept, and is measurable |
| `CVNet.Traj.OneStep` | Local constants and one step of the trajectory differences |
| `CVNet.Traj.Pointwise` | Pointwise inequalities for one step |
| `CVNet.Traj.ProductLaw` | Product laws: changing one coordinate, Fubini at one point, comparison of moments |
| `CVNet.Traj.SecondBound` | Pointwise bound for double deletions from the inductive bounds |
| `CVNet.Traj.StackNorm` | The operator norm of the data matrix controls all readouts |
| `CVNet.Transformer.ArchitectureBars` | Two published network structures: four conclusions for both scores |
| `CVNet.Transformer.Architectures` | Two published network structures |
| `CVNet.Transformer.Attention` | Error bars for the attention network |
| `CVNet.Transformer.AttentionCrossEntropy` | The attention network scored by the cross-entropy |
| `CVNet.Transformer.AttentionDefs` | Single-head softmax attention: definition and smoothness |
| `CVNet.Transformer.AttentionExample` | An example with explicit numbers |
| `CVNet.Transformer.AttentionRegression` | The attention network for regression with Gaussian noise |
| `CVNet.Transformer.AxiomCheck` | Axioms used by the results on transformers |
| `CVNet.Transformer.BeatsChance` | Fine-tuning a transformer under elementary conditions |
| `CVNet.Transformer.Binary` | Binary classification: logistic loss and Brier score |
| `CVNet.Transformer.BinaryNoise` | Networks on several tokens: label noise and a lower bound for the true variance |
| `CVNet.Transformer.Block` | Transformer blocks: definition and closure properties |
| `CVNet.Transformer.Classifier` | The transformer classifier: definition and smoothness |
| `CVNet.Transformer.ClassifierBars` | Fine-tuning a transformer: four conclusions for cross-entropy and Brier score |
| `CVNet.Transformer.FullBatch` | Full-batch gradient descent as a special case |
| `CVNet.Transformer.Main` | Error bars for transformers: full fine-tuning and LoRA |
| `CVNet.Transformer.Minibatch` | Mini-batch momentum with weight decay as a special case |
| `CVNet.Transformer.Multiclass` | Multiclass classification: softmax cross-entropy and Brier score |
| `CVNet.Transformer.MulticlassNoise` | Multiclass classification: better than chance and noisy labels |
| `CVNet.Transformer.RegressionLaw` | Regression data: arbitrary inputs, bounded signal, Gaussian noise |
| `CVNet.Transformer.RegressionNetwork` | Regression with noise: no condition on the variance |
| `CVNet.Transformer.Smoothness` | Smoothness of softmax, normalisations and activation functions |
| `CVNet.Transformer.SquaredLoss` | Networks on several tokens for regression |
| `CVNet.Transformer.TokenNetworks` | Networks on several tokens: the general theorem |
| `CVNet.Transformer.TokenNetworksUnbounded` | Networks on several tokens with an unbounded score |
| `CVNet.Transformer.TokenReadout` | Readouts of several tokens and their moments |
| `CVNet.Transformer.Vocabulary` | Fine-tuning a transformer with vocabulary input |
| `CVNet.Transformer.VocabularyMinibatch` | Fine-tuning a transformer by mini-batch momentum with weight decay |
| `CVNet.TransformerAdamW` | Fine-tuning a Transformer with AdamW |
| `CVNet.TransformerDropout` | The Transformer with dropout |
| `CVNet.TransformerNoise` | Fine-tuning a Transformer with dropout and other random noise in the training passes |
| `CVNet.TransformerOptimizer` | Fine-tuning a Transformer with any smooth optimizer |
| `CVNet.TransformerWeights` | The weights during training, and laws used as witnesses |
| `CVNet.TwoFoldHistory` | Two retained folds for linear-history training and for tanh networks: integrability, and widths in mean |
| `CVNet.TwoFoldIntegrable` | Two retained folds: integrability and measurability inside the conclusion |
| `CVNet.TwoFoldWitness` | The hypotheses of the two-fold theorem for tanh networks are satisfiable, by training runs with non-zero step sizes |
| `CVNet.TwoFolds.AnyChoice` | Two folds suffice: choosing the pair after seeing the data |
| `CVNet.TwoFolds.Defs` | Reading two folds only: definitions |
| `CVNet.TwoFolds.Exchange` | Exchangeability of fold pairs |
| `CVNet.TwoFolds.History` | Two folds suffice: linear-history rules and `tanh` networks |
| `CVNet.TwoFolds.KeepTwo` | Setting initial values and weights of all other folds to zero |
| `CVNet.TwoFolds.Main` | Two folds suffice: main theorem |
| `CVNet.TwoFolds.PairReading` | Two folds suffice for a pair fixed in advance |
| `CVNet.TwoFolds.TwoPasses` | Two folds suffice: one forward and one backward pass |
| `CVNet.TwoFolds.Width` | Two folds suffice: widths |
| `CVNet.Unbounded.AugmentResponse` | Moving the response into the readout |
| `CVNet.Unbounded.Bars` | Four conclusions on error bars in one statement |
| `CVNet.Unbounded.Cover` | An abstract lemma on coverage |
| `CVNet.Unbounded.CoverRate` | Coverage with a rate |
| `CVNet.Unbounded.CoverageRate` | Rates of convergence for the coverage, for unbounded scores |
| `CVNet.Unbounded.CrossEntropyVariance` | Cross-entropy: the true variance is bounded away from zero |
| `CVNet.Unbounded.Cutoff` | A smooth cutoff function |
| `CVNet.Unbounded.Decomposition` | The decomposition of the true variance for unbounded scores |
| `CVNet.Unbounded.Defs` | Instances with an unbounded evaluation score, and their truncations |
| `CVNet.Unbounded.Envelope` | Existence of a moment envelope |
| `CVNet.Unbounded.GaussianMoments` | The first four moments of the normal law |
| `CVNet.Unbounded.History` | General linear history updates with an unbounded score |
| `CVNet.Unbounded.Normal` | Normal approximation for unbounded procedures |
| `CVNet.Unbounded.NormalRate` | Normal approximation with a rate for unbounded procedures |
| `CVNet.Unbounded.QuadraticForms` | Quadratic forms of the table and their truncation errors |
| `CVNet.Unbounded.Rademacher` | The estimator with random signs for unbounded scores |
| `CVNet.Unbounded.Reading` | The correction read from a single training pass, for unbounded scores |
| `CVNet.Unbounded.ReadingWellDefined` | The reading theorem is well posed for unbounded scores |
| `CVNet.Unbounded.Refit` | Variance estimate and coverage for unbounded scores, with deletion and retraining |
| `CVNet.Unbounded.RegressionLaw` | A regression law: a bounded function of projections plus Gaussian noise |
| `CVNet.Unbounded.RegressionMoments` | Moments of regression samples |
| `CVNet.Unbounded.RegressionVariance` | Regression: the true variance is bounded away from zero |
| `CVNet.Unbounded.Response` | The main theorems for an unbounded response |
| `CVNet.Unbounded.Restate` | Definitions and conditions checked one by one |
| `CVNet.Unbounded.Seed` | Random initial values, batches and schedules |
| `CVNet.Unbounded.SmoothedIndicator` | From a Stein identity to a quantitative bound for distribution functions |
| `CVNet.Unbounded.SquaredLoss` | Growth of the squared loss |
| `CVNet.Unbounded.Statistics` | The error of the truncation in all statistics |
| `CVNet.Unbounded.SteinSolution` | The solution of Stein's equation for Lipschitz test functions |
| `CVNet.Unbounded.Switch` | Smooth switches and power means of the response |
| `CVNet.Unbounded.TangentTable` | The table of tangent readings under truncation |
| `CVNet.Unbounded.TanhCrossEntropy` | `tanh` networks trained and scored by the cross-entropy |
| `CVNet.Unbounded.TanhCrossEntropyVariance` | Cross-entropy below `log 2` and label noise replace the variance condition |
| `CVNet.Unbounded.TanhNoVarianceAssumption` | Networks of arbitrary depth without a condition on the variance |
| `CVNet.Unbounded.TanhSquared` | `tanh` networks for regression, trained and scored by the squared loss |
| `CVNet.Unbounded.TruncationError` | The error of the truncation |
| `CVNet.Unbounded.VarianceLower` | First-order lower bound for the true variance, for unbounded scores |
| `CVNet.Unbounded.WellDefined` | Readings and coverage events are measurable and integrable |
| `CVNet.Unbounded.WitnessCorrection` | Witness: an instance whose correction has expectation `K/(K-1)` |
| `CVNet.Unbounded.WitnessCrossEntropy` | Witness: the premises for the cross-entropy can hold together |
| `CVNet.Unbounded.WitnessRegression` | Witness: the averages are normalised |
| `CVNet.UniformBatches` | Batches drawn uniformly at random |
| `CVNet.Variance.Centering` | The quadratic form of the centred table against that of the deletion table |
| `CVNet.Variance.EfronStein` | Bounded measurable functions, re-integration of a coordinate, Efron–Stein on finite index sets |
| `CVNet.Variance.QuadraticForm` | Removing one point from the quadratic form of the deletion table |
| `CVNet.Variance.SampleVariance` | Sample variance and centring terms |
| `CVNet.Variance.WithinFold` | Within-fold sample variance against conditional variance |
| `CVNet.Width.CoverInstance` | From mean absolute error to coverage, for problem instances |
| `CVNet.Width.DhatError` | First-order error of `D̂` and of the quadratic form of the deletion table |
| `CVNet.Width.FromL1` | Accurate variance estimates give accurate widths |

## EchoFit

Two more fits, the second planned after the first has been read: a valid interval for every symmetric learner that is stable under deletions, without looking inside the training.

| module | content |
|---|---|
| `EchoFit.BDeriv` | Derivative of the average over a random subset along a segment of selection probabilities |
| `EchoFit.BKappa` | The average first-order table is Lipschitz in the selection probabilities |
| `EchoFit.BLinear` | The response to a random group is linear in mean square |
| `EchoFit.BMean` | The average response of a tame set function is its first-order expansion |
| `EchoFit.BMove` | Removing a set of points moves the losses by at most twice `ℓ` times the root of its size |
| `EchoFit.BTail` | Tails of the group size and of linear statistics, by moment generating functions |
| `EchoFit.CAbs` | The term with the smoothed absolute value is negligible |
| `EchoFit.CFirst` | The first of the two fits |
| `EchoFit.CMat` | Two matrices applied to the centred indicators |
| `EchoFit.CMean` | The mean of the term with the smoothed absolute value |
| `EchoFit.COdd` | The mean of the odd function `gf` of a linear statistic is small |
| `EchoFit.CPsi` | The smoothed absolute value: bounds in one variable |
| `EchoFit.CQuad` | The product form reads the trace form |
| `EchoFit.Core` | The finite-dimensional core: its statement and the rare events |
| `EchoFit.CoreAlg` | From the difference of the two group means to the centred sum |
| `EchoFit.CoreBound` | Average over the second group, for a fixed first group |
| `EchoFit.CoreFinal` | The finite core without assumptions |
| `EchoFit.CoreMain` | The finite core |
| `EchoFit.CoreSecond` | Average over the second group, for every first group |
| `EchoFit.CoreTables` | The first group: tables, linear part, error of the linear part |
| `EchoFit.Cover` | From the mean error of the reading to the interval |
| `EchoFit.Crude` | Bounds that hold for every data set |
| `EchoFit.Cube` | Calculus on random subsets |
| `EchoFit.DConvex` | Convex losses with a ridge penalty: any number of steps and any learning time |
| `EchoFit.DEqual` | Learners that treat all folds alike |
| `EchoFit.DExact` | Exact fits of convex losses with a ridge penalty |
| `EchoFit.DExactUse` | A few extra fits for exact ridge-penalised logistic regression |
| `EchoFit.DFarRead` | Deletion tables from an absolute bound on held-out readouts |
| `EchoFit.DFineTune` | A few extra fits for Transformers fine-tuned with AdamW |
| `EchoFit.DLogistic` | A few extra fits for ridge-penalised convex training |
| `EchoFit.DMean` | The second extra fit: its average |
| `EchoFit.DOneStep` | One gradient step in the proportional regime keeps the deletion tables bounded after any number of deletions |
| `EchoFit.DOptim` | Training with a smooth optimizer keeps its deletion tables bounded after any number of deletions |
| `EchoFit.DSecond` | The second extra fit, for a fixed first group |
| `EchoFit.DSecondFinal` | The second of the two fits, without hypotheses |
| `EchoFit.DSize` | The second extra fit: sizes of the weights and of the scale factor |
| `EchoFit.DSmooth` | Smooth training keeps its deletion tables bounded after any number of deletions |
| `EchoFit.DSoftmax` | A few extra fits for a linear classifier on frozen features |
| `EchoFit.DStepTables` | Any number of gradient steps, with inputs of growing dimension: the deletion tables |
| `EchoFit.DSteps` | Any number of gradient steps, with inputs of growing dimension |
| `EchoFit.DTwoRead` | Single readouts of a two-layer network in dimension of order `√n` |
| `EchoFit.DUse` | A few extra fits for gradient training |
| `EchoFit.DVar` | The second extra fit: its variance |
| `EchoFit.DataMoment` | Mean square of the two parts of the variance, read from the data |
| `EchoFit.DataTame` | From the learner to one pair of folds |
| `EchoFit.Defs` | Two more fits read the missing term: definitions |
| `EchoFit.DiceInt` | The random numbers of the algorithm: integrals are finite sums, and `Ĉ` is measurable |
| `EchoFit.EErr` | The error of the first-order prediction is a sum against the centred indicators |
| `EchoFit.ELam` | The remainders in units of the scale factor: size and change when one point is added |
| `EchoFit.EOrth` | Almost orthogonal sums over a random subset |
| `EchoFit.ERem` | The remainder of the first-order expansion of an average |
| `EchoFit.EResp` | The centred response and its change when one more point is removed |
| `EchoFit.ESharp` | The error of the first-order prediction averages out over the first group |
| `EchoFit.ESharpAll` | The sharp error of the first-order prediction, without assumptions on other blocks |
| `EchoFit.ESize` | Sizes attached to one first group, and their change when one point is added |
| `EchoFit.EStep` | Changes of the scaled remainder when one point is added to the first group |
| `EchoFit.EWgt` | The weights and the scale factor are Lipschitz in the response |
| `EchoFit.Facts` | Elementary facts on the sizes, the weights and the selection probabilities |
| `EchoFit.Final` | Two more fits are enough |
| `EchoFit.Iface` | The statements that are proved separately |
| `EchoFit.Keep` | Two folds only: the covariance of a pair of folds |
| `EchoFit.Limit` | Two more fits in the limit |
| `EchoFit.PairRead` | The form of one pair and its version centred on both sides |
| `EchoFit.Read` | The reading of one pair of folds against the contribution of that pair |
| `EchoFit.Rounds` | Guarantees for one round and for averages over rounds |
| `EchoFit.Spell` | Two more fits, every definition written out |
| `EchoFit.Statements` | Two more fits read the missing term of the cross-validation variance |
| `EchoFit.Total` | Probability estimates used in the assembly |

## BlindFit

Fits planned before any result is read: for every number of them there are learners for which they miss the correction, while two fits, the second planned after the first has been read, find it.

| module | content |
|---|---|
| `BlindFit.AClass` | Good tables satisfy the conditions of the theorem on two more fits |
| `BlindFit.AEcho` | Two more fits, the second chosen after the first, read the ratio of the two parts of the variance |
| `BlindFit.AGood` | Most tables are good |
| `BlindFit.ALimit` | The limit of many data points: one look reads the ratio, and no number of preset fits does |
| `BlindFit.ANum` | The numbers `share`, `dBar`, `cBar` |
| `BlindFit.AOf` | The theorem from the three separate blocks |
| `BlindFit.AParts` | The conditions and the two parts of the variance, written with the losses, the risks and finite averages |
| `BlindFit.ARead` | The reading from two more fits, written with the losses and the random numbers |
| `BlindFit.ASpell` | One look beats every schedule, every definition written out |
| `BlindFit.ASub` | Consequences, every definition written out: training sets that are parts of the data, and the number of fits needed |
| `BlindFit.ATwo` | Two tables that look the same: the lower bound for refits fixed in advance |
| `BlindFit.BChi` | Independent normals with different variances against standard normals |
| `BlindFit.BCols` | Orthonormal combinations of the columns of the table |
| `BlindFit.BRotate` | What `r` combinations of the columns of the table reveal |
| `BlindFit.CCore` | Block C, part 5: the mean square error of one average for the random table |
| `BlindFit.CMean` | Block C, part 6: the two parts of the variance for most tables |
| `BlindFit.CPairs` | Block C, part 3: covariances of the scores at different points |
| `BlindFit.CSin` | Block C, part 1: products of two sines of linear forms in independent standard normal numbers |
| `BlindFit.CSplit` | Block C, part 2: the two parts of the variance as averages over independent uniform points |
| `BlindFit.CTotal` | Block C, part 7: the cross-fold part of the variance, and the total |
| `BlindFit.CVar` | Block C, part 4: the mean square error of one average |
| `BlindFit.DFinal` | Deletion differences of the table learner: most tables and most samples |
| `BlindFit.DGauss` | A block of independent standard normal numbers: the largest entry and the operator norm |
| `BlindFit.DTidy` | Deletion differences of the table learner: bounds on the table give bounds on the differences |
| `BlindFit.DTrig` | Deletion differences of the table learner: trigonometric identities and bounds |
| `BlindFit.Defs` | Refits that are fixed in advance: definitions |
| `BlindFit.Final` | One look beats every schedule of refits: the theorem without assumptions on the blocks |
| `BlindFit.Iface` | Refits that are fixed in advance: the statements that are proved separately, and the theorem |
| `BlindFit.OneClass` | One class of learners for every number of preset fits up to a bound, every definition written out |
| `BlindFit.Statements` | The final statements |

## OneFit

One more fit is enough if it is planned after the held-out losses have been read; the same fit can replace one of the `K` ordinary fits, so that no more than `K` models are trained in total.

| module | content |
|---|---|
| `OneFit.ACrude` | The reading for every data set and the target in mean |
| `OneFit.AFinal` | One pair of folds, one more fit |
| `OneFit.AInner` | The mean error of the reading for good data |
| `OneFit.AMean` | The mean error of one reading, from the separate statements |
| `OneFit.APair` | The product of the two first-order tables against the form of a pair of folds |
| `OneFit.ARate` | The size of the error terms |
| `OneFit.BControl` | The deleted points are a fair control group |
| `OneFit.BCount` | Averages over a random group, weighted by the inverse selection probabilities |
| `OneFit.BCross` | A model and the points it has not seen |
| `OneFit.BSpelled` | The control group, every definition written out |
| `OneFit.Base` | First facts about the reading from one more fit |
| `OneFit.CCentred` | The centred part |
| `OneFit.COrtho` | Averages of the centred losses are almost orthogonal |
| `OneFit.CRisk` | The loss at a new point as a function of the removed group |
| `OneFit.CTables` | The tables of the centred losses |
| `OneFit.DCurve` | The average over a random group as a function of the selection probabilities |
| `OneFit.DNoise` | The average over the fold varies little with the random group |
| `OneFit.DScale` | Random groups with selection probabilities at most `h / b` |
| `OneFit.DSignal` | The signal: selection probabilities that are linear in the losses |
| `OneFit.Defs` | One more fit reads the missing term: definitions |
| `OneFit.EChoice` | The pair of folds may be chosen after looking at the results |
| `OneFit.EDrop` | The folds other than `q` |
| `OneFit.EFinal` | One more fit is enough, and `K` training runs in total are enough |
| `OneFit.EFit` | One more fit is enough |
| `OneFit.ELast` | Only `K` training runs in total |
| `OneFit.ELastLimit` | Only `K` training runs in total, in the limit |
| `OneFit.ELastSpell` | Only `K` training runs in total, every definition written out |
| `OneFit.ELastSym` | `K` training runs in total, for learners that treat all folds alike |
| `OneFit.ELimit` | One more fit in the limit |
| `OneFit.ELimitSpell` | Large samples, every definition written out |
| `OneFit.ERate` | The group size `n^{4/5}` |
| `OneFit.ERateSpell` | Rates in powers of the number of data points, every definition written out |
| `OneFit.ERounds` | Several pairs of folds, one more fit each |
| `OneFit.EScale` | Smaller groups and moderate sample sizes |
| `OneFit.ESpell` | One more fit, every definition written out |
| `OneFit.FAverage` | The mean error of the average of several readings |
| `OneFit.FBert` | BERT-Mini with AdamW: an instance without any hypothesis left |
| `OneFit.FControl` | The error of the control group, averaged over the random group |
| `OneFit.FConvex` | One fit after a look, for convex training with a ridge penalty |
| `OneFit.FExact` | Exact logistic regression as a learner |
| `OneFit.FFinal` | The ratio and the dividing line, without hypotheses |
| `OneFit.FGame` | The dividing line as a comparison of rules |
| `OneFit.FGradient` | One fit after a look, for gradient training |
| `OneFit.FLine` | The dividing line: fits chosen in advance, however many, against one fit chosen after a look |
| `OneFit.FLineSpell` | The dividing line, every definition written out |
| `OneFit.FLogistic` | One fit after a look, for logistic regression |
| `OneFit.FLogisticInstance` | The conditions of the spelled-out statements for logistic regression can be met |
| `OneFit.FLogisticMany` | Logistic regression: `m + 1` fits, and the `K`-fold run and `m` more fits, every definition written out |
| `OneFit.FLogisticSpell` | Logistic regression: two fits, `K` fits and `K + 1` fits, every definition written out |
| `OneFit.FMany` | Every further fit improves the reading |
| `OneFit.FManyFinal` | `m` more fits: the final statements |
| `OneFit.FManyRatio` | `m + 1` fits in total: the ratio of the two parts of the variance |
| `OneFit.FPin` | Losses at deleted points, averaged over the random group |
| `OneFit.FRatio` | One more fit reads the ratio of the two parts of the variance |
| `OneFit.FRounds` | Several looks at the same pair of folds |
| `OneFit.FTransformer` | One fit after a look, for Transformers fine-tuned with AdamW |
| `OneFit.FTwo` | Two fits with a look between them |
| `OneFit.FTwoLine` | The dividing line for two fits |
| `OneFit.FUse` | One fit after a look, for concrete learners: the interface |
| `OneFit.Iface` | The statements that are proved separately |

## NoSignal

Classifiers on data without signal: the exact limit of the variance of the cross-validated accuracy, and the factor by which the conventional standard error is too small.

| module | content |
|---|---|
| `NoSignal.Arc` | The arctangent as a sine integral, and a double Gaussian integral |
| `NoSignal.Binom` | The constant `μ_{K,b}` and its limit |
| `NoSignal.Bound` | The second moment of the signed sum, with the smoothing level chosen |
| `NoSignal.Col` | One feature: exchangeability and two covariance bounds |
| `NoSignal.ColQ` | The covariance between folds of the contributions of one feature is at most `μ_{K,b} / L` |
| `NoSignal.Core` | The main term on good rows, and the effect of bad rows |
| `NoSignal.Defs` | Labels without signal: definitions |
| `NoSignal.Det` | The nearest-mean rule: the deterministic part |
| `NoSignal.Esp` | Elementary symmetric polynomials of a training column: moments |
| `NoSignal.Feat` | Moments of inner products of Gaussian features |
| `NoSignal.Final` | Labels without signal: both theorems written out, and the factor `√(1 + 2/π)` |
| `NoSignal.Law` | Independent fair signs as a uniform average |
| `NoSignal.NMBound` | The nearest-mean rule: an explicit bound |
| `NoSignal.NMean` | The nearest-mean rule: expectations over the features |
| `NoSignal.NcmAvg` | The nearest-class-mean rule: averages over the labels |
| `NoSignal.NcmBound` | The nearest-class-mean rule: an explicit bound |
| `NoSignal.NcmConv` | The nearest-class-mean rule: the convention for an absent class does not matter |
| `NoSignal.NcmDet` | The nearest-class-mean rule with random class counts and midpoint: the score |
| `NoSignal.NcmErr` | The nearest-class-mean rule: the explicit error tends to zero |
| `NoSignal.NcmErrDef` | The nearest-class-mean rule: the explicit error |
| `NoSignal.NcmFinal` | The nearest-class-mean rule: the limit |
| `NoSignal.NcmMom` | The nearest-class-mean rule: expectations over the features |
| `NoSignal.NcmSpell` | The nearest-class-mean rule: the theorem written out |
| `NoSignal.Near` | Rules that are nearly linear in the labels |
| `NoSignal.NearTail` | Rules that are nearly linear in the labels, with a condition on the remainder |
| `NoSignal.NearestMean` | The nearest-mean rule: the limit |
| `NoSignal.Ols` | Least squares: comparison of the score with a label-linear score |
| `NoSignal.OlsExist` | Least squares: the fit exists and leaves out its own fold |
| `NoSignal.OlsFinal` | Least squares: an explicit bound |
| `NoSignal.OlsLim` | Least squares: the limit |
| `NoSignal.OlsMom` | Least squares: expectations over the features |
| `NoSignal.Pair` | A pair of points: products of cosines compared with a Gaussian kernel |
| `NoSignal.PairBound` | A pair of points: the bound after the sign has been smoothed |
| `NoSignal.PairP` | One feature, two points in different folds: mixed trigonometric moments |
| `NoSignal.PairQ` | Independent features: the joint sine moment of two scores |
| `NoSignal.PairR` | The joint sine moment of two scores: main term and explicit error |
| `NoSignal.Pow` | Differences of powers of complex numbers |
| `NoSignal.PsiPair` | From joint sine moments to the covariance of the smoothed signs |
| `NoSignal.SelFinal` | Rules that use the labels: the theorem written out |
| `NoSignal.SelLim` | Rules that use the labels: limits |
| `NoSignal.SelMain` | Rules that use the labels: the variance of the number of errors |
| `NoSignal.SelModel` | Rules that use the labels: the original variables |
| `NoSignal.SelVar` | Rules that use the labels: the variance for finite samples |
| `NoSignal.Sharp` | Rules that use the labels: the upper bound is attained |
| `NoSignal.Signs` | Averages over the sign cube |
| `NoSignal.Stab` | Stability of the part of the sum between folds |
| `NoSignal.Trig` | Scalar inequalities and the cosine transform of `exp (-δ\|u\|)` |
| `NoSignal.Values` | Numerical values of the factors |
| `NoSignal.VarianceBound` | Labels without signal, finite samples: the variance of the error rate |
| `NoSignal.Walsh` | Walsh expansion on the sign cube |
| `NoSignal.Weights` | Sums over the normalized weights |

## Freeze

Choices made during training, such as the stopping time or a penalty, can be kept fixed when points are deleted; training with contracting steps, for which the textbook interval is right.

| module | content |
|---|---|
| `Freeze.Compare` | Comparing a learner with a reference learner |
| `Freeze.CompareCoverage` | Coverage by comparison with a reference learner: the theorem |
| `Freeze.CompareMain` | Coverage by comparison with a reference learner |
| `Freeze.ConstantStep` | Fixed batch and step size: `C_n = O(1 / n)`, with every definition written out |
| `Freeze.ConstantStepCoverage` | Fixed batch and step size: coverage of the standard interval, with every definition written out |
| `Freeze.Contractive` | Contractive training steps with preset batches: the part of the variance between folds is `O(1 / n)` |
| `Freeze.ConvexStep` | Convex smooth losses with a ridge penalty |
| `Freeze.Fitted` | The gap between two sets of fold models |
| `Freeze.FittedTail` | The gap between two sets of fold models: a bound in probability |
| `Freeze.FrozenCoverage` | Coverage of the interval that keeps tuned quantities fixed in the deletions |
| `Freeze.FrozenTable` | Deletions may keep a tuned quantity at its full-data value: the two tables give the same variance up to `O(1 / n)` |
| `Freeze.Interval` | The studentized statistic and the interval |
| `Freeze.Mix` | Drawing part of the sample again; the sample variance and the mean of the squares |
| `Freeze.NonconvexCoverage` | Coverage of the standard interval for nonconvex losses with a ridge penalty, written out |
| `Freeze.NonconvexExample` | The example with nonconvex losses and a ridge penalty, written out |
| `Freeze.Perturb` | Coverage when the centre and the variance estimate are both perturbed |
| `Freeze.RecentCoverage` | Coverage of the standard interval when the models depend on few data points |
| `Freeze.RecentData` | Models that depend on few data points |
| `Freeze.RecentInterval` | Coverage of the standard interval when the models depend on few data points: conclusion |
| `Freeze.RecentSteps` | Contractive steps forget their past |
| `Freeze.RidgeCoverage` | Coverage of the standard interval for mini-batch gradient descent with a ridge penalty, written out |
| `Freeze.RidgeExample` | The example with convex losses and a ridge penalty, written out |
| `Freeze.SgdSteps` | Mini-batch gradient steps with a ridge penalty: facts used in the examples |
| `Freeze.StoppingRule` | Any stopping rule, any tuning rule: coverage when the chosen value falls in a preset window |
| `Freeze.StoppingTime` | Early stopping by any rule: conditions along the training path |
| `Freeze.TableDifference` | The two-way product sum of two tables that differ by a gradient times a displacement |
| `Freeze.TunedLearner` | A learner with a tuned quantity satisfies the deletion-table interface |
| `Freeze.TunedSecond` | The second-order deletion table of a learner with a tuned quantity |
| `Freeze.VaryingTerms` | Studentized sums of independent, not identically distributed, bounded terms |

## PolyPrice

The price of keeping only loss tables, for gradient training with any number of steps and for the three orders of training; the same for the model trained on all data.

| module | content |
|---|---|
| `PolyPrice.AsymCore` | The star-shaped pair: probabilistic core |
| `PolyPrice.AsymCov` | The star-shaped pair: comparison of covariances |
| `PolyPrice.AsymDuo` | Training rules whose batches are fixed by index |
| `PolyPrice.AsymFlat` | The star-shaped pair in flat coordinates: tables, identities, moments of lengths |
| `PolyPrice.AsymGram` | The star-shaped pair: linear forms and distance of the Gram matrices |
| `PolyPrice.AsymHeadline` | One table of constants: factor 1 with the training run, `√K` with the loss table only |
| `PolyPrice.AsymHyp` | The star-shaped training rule satisfies the hypotheses |
| `PolyPrice.AsymLeaf` | The star-shaped pair: leaf noise |
| `PolyPrice.AsymLower` | Lower bound: with batches fixed by index, reading only the loss table costs at least `√K` |
| `PolyPrice.AsymMdl` | The star-shaped pair: scores in sample coordinates |
| `PolyPrice.AsymMove` | The star-shaped pair: from covering `R̄` to covering the unsquashed target |
| `PolyPrice.AsymOrder` | Three prices, determined by the order of training |
| `PolyPrice.AsymPath` | Batches fixed by index: lower bound when the loss table of every step is kept |
| `PolyPrice.AsymPrice` | Without symmetry of the training, the price is exactly `√K` |
| `PolyPrice.AsymRule` | The star-shaped training rule |
| `PolyPrice.AsymSanity` | Checks on the definition of batches fixed by index |
| `PolyPrice.AsymStat` | The star-shaped pair: true variance, within-fold variance and mean risk |
| `PolyPrice.AsymTab` | The star-shaped training rule: formulas for parameters and loss tables |
| `PolyPrice.AsymVar` | The star-shaped pair: variance identities |
| `PolyPrice.Attain` | Reading only the loss table: an interval that attains the factor on the hard pair |
| `PolyPrice.Combine` | One table of constants for the lower and the upper bound |
| `PolyPrice.Core` | The probabilistic core |
| `PolyPrice.CvCoef` | Comparison of covariances: coefficients |
| `PolyPrice.CvCov` | Comparison of covariances: conclusion |
| `PolyPrice.CvGram` | Comparison of covariances: distance of the Gram matrices |
| `PolyPrice.CvInt` | Comparison of covariances: expected error |
| `PolyPrice.CvLin` | Comparison of covariances: linear representation |
| `PolyPrice.Defs` | The hard pair of degree `r`: definitions |
| `PolyPrice.DeployedAll` | The statements on the model trained on all the data |
| `PolyPrice.DeployedCorrected` | The corrected centre of Burman (1989) |
| `PolyPrice.DeployedFixed` | A fixed network and a fixed population |
| `PolyPrice.DeployedHeadline` | The headline for the model that is deployed |
| `PolyPrice.DeployedNet` | The deployed model of a tanh network |
| `PolyPrice.DeployedPair` | The deployed model on the hard pair |
| `PolyPrice.DeployedPairGap` | On the hard pair the deployed risk is the average fold risk up to `O(1/(H √n))` |
| `PolyPrice.DeployedParams` | The hard pair, with the height of the squashed score left free |
| `PolyPrice.DeployedPrice` | Keeping only the loss tables costs the same factor when the target is the deployed model |
| `PolyPrice.DeployedRead` | The trace-reading interval covers the risk of the deployed model |
| `PolyPrice.DeployedSwap` | On the hard pair a set read from the loss tables covers the two targets with the same probability |
| `PolyPrice.DeployedTrueWidth` | The width of the reading interval against the true deviation for the deployed target |
| `PolyPrice.Duo` | Hard pairs and intervals: the terms used in the statements |
| `PolyPrice.Fluc` | The covariance block on the hard side: mean and fluctuations |
| `PolyPrice.GramC` | Total variation between two families of Gaussian linear forms |
| `PolyPrice.Headline` | The main theorem: the price of discarding the training run |
| `PolyPrice.Leaf` | Leaf noise: conditional law and moments of the conditional variance |
| `PolyPrice.LeafE` | Leaf noise on the easy side |
| `PolyPrice.LeafH` | Leaf noise on the hard side |
| `PolyPrice.Len` | Moments of lengths |
| `PolyPrice.Lift` | Additional information in the sample that nothing uses |
| `PolyPrice.Mo` | Functions with finite moments of all orders |
| `PolyPrice.Path` | Keeping the loss table of every step |
| `PolyPrice.PathGate` | Gate functions and a clock coordinate |
| `PolyPrice.PathHyp` | The rule with unit step size satisfies the hypotheses |
| `PolyPrice.PathLower` | Lower bound when the loss table of every step is kept |
| `PolyPrice.PathRule` | A training rule with unit step size at every step |
| `PolyPrice.Poly` | Expectations of polynomials in the slots |
| `PolyPrice.Price` | The price of reading only the loss table is exactly `√(1+c)` |
| `PolyPrice.ReadLow` | Lower bound for the width of the interval read from the training run |
| `PolyPrice.ReadSide` | Keeping the training run: uniform coverage and width |
| `PolyPrice.Resample` | Replacing the target by a Gaussian approximation, for measurable confidence sets |
| `PolyPrice.SameD` | The two populations have the same within-fold variance |
| `PolyPrice.SetRead` | Arbitrary measurable confidence sets |
| `PolyPrice.SlotM` | Moments of a single slot |
| `PolyPrice.Split` | Three statements that make up the probabilistic core |
| `PolyPrice.TrainAbs` | The error caused by the squashing of the score |
| `PolyPrice.TrainAbs2` | Error bounds for true variance, within-fold variance and mean risk |
| `PolyPrice.TrainHyp` | Both populations of the hard pair satisfy the hypotheses |
| `PolyPrice.TrainKap` | The table of constants of the hard pair |
| `PolyPrice.TrainLaw` | Law of the sample and flat coordinates |
| `PolyPrice.TrainLower` | Lower bound: reading only the loss table costs the factor `√(1+c)` |
| `PolyPrice.TrainMdl` | The fold models satisfy the conditions of the abstract layer |
| `PolyPrice.TrainMom` | Moments of the score at a new point |
| `PolyPrice.TrainRule` | The training rule of the hard pair |
| `PolyPrice.TrainSet` | The hard side: covering `R̄` is almost covering the unsquashed target |
| `PolyPrice.TrainStat` | True variance, within-fold variance and mean risk of the two populations |
| `PolyPrice.TrainTrans` | Transfer of the lower bound |
| `PolyPrice.TwoFold` | The headline with a reading of two folds |
| `PolyPrice.Usual` | The textbook interval on the two populations |
| `PolyPrice.VarE` | The variance identity on the easy side |
| `PolyPrice.VarG` | The variance identity: common part |
| `PolyPrice.VarH` | The variance identity on the hard side |
| `PolyPrice.VarId` | The variance identity |
| `PolyPrice.Widen` | Widths in units of the true width, and arbitrary confidence sets |

## Ladder

Four things that can be kept from one cross-validation run, and the length of the shortest honest interval for each.

| module | content |
|---|---|
| `Ladder.AnyDefs` | K-fold cross-validation with an arbitrary learner: definitions |
| `Ladder.AnyEffects` | What one fold does to the model scored on another |
| `Ladder.AnyEnvelope` | The disagreement envelope, for every learner |
| `Ladder.AnyGroups` | Grouped retraining, for every learner |
| `Ladder.AnyNoLabels` | The disagreement can be read without labels |
| `Ladder.AnyResample` | Replacing observations by fresh ones |
| `Ladder.AnySharp` | The envelope is attained by a symmetric learner with losses in `[0,1]` |
| `Ladder.AnySharpFolds` | The second half of the envelope is attained by a learner that sees the folds |
| `Ladder.AnySharpLabels` | For the misclassification loss the constant `(K-1)/2` cannot be improved |
| `Ladder.AnySharpOne` | Leave-one-out with the misclassification loss: the bound is attained at every rate of disagreement up to one half |
| `Ladder.AnyTail` | A finite-sample guarantee for every learner |
| `Ladder.AnyValidMean` | A finite-sample guarantee for every learner |
| `Ladder.AnyWorst` | Every learner, held-out losses only: the factor `K` |
| `Ladder.CalmInputs` | On calm data the final models can be compared without labels |
| `Ladder.CalmLaw` | A loss table made of label noise, next to the loss table of networks that have learned something |
| `Ladder.CalmModel` | The calm population |
| `Ladder.CalmPair` | The second rung is strictly below the first |
| `Ladder.CalmParams` | The hard and the calm population: parameters and numbers |
| `Ladder.EveryLearner` | The ladder for every learner, in one statement |
| `Ladder.FourRungs` | The more is kept, the less is paid |
| `Ladder.FreshBlocks` | Linear forms in blocks |
| `Ladder.FreshChain` | The same statement when the loss tables of all training steps are kept |
| `Ladder.FreshCore` | Predictions at fresh inputs are nearly independent of the training data |
| `Ladder.FreshGram` | The covariance of the predictions of the fold models at a fresh input |
| `Ladder.FreshInputs` | The final models at fresh inputs without labels |
| `Ladder.FreshNet` | The losses of the final models at fresh points, for the pair of populations of the lower bound |
| `Ladder.FreshParams` | The hard and the easy population of the lower bound, with as many groups as wanted |
| `Ladder.FurtherRecord` | A further record that is nearly independent of the data does not shorten the interval |
| `Ladder.GaussShift` | Shifting a standard Gaussian vector |
| `Ladder.LeaveOneOut` | Leave-one-out: held-out losses alone never give an interval that shrinks |
| `Ladder.ModelsPay` | The final models and fresh points do not replace the training record |
| `Ladder.NetBridge` | From gradient-trained networks to general `K`-fold procedures |
| `Ladder.NetCover` | The interval that uses the disagreement of the final models covers |
| `Ladder.NetGroups` | Grouped retraining of a gradient-trained network |
| `Ladder.NetInterval` | The interval that keeps the final models: gradient-trained networks |
| `Ladder.NetPairFold` | The disagreement of two fold models concentrates, for gradient-trained networks |
| `Ladder.NetReading` | The disagreement read at fresh points does not fall short |
| `Ladder.NetWidth` | The width of the interval that uses the disagreement of the final models |
| `Ladder.OneClass` | One class, one training procedure, one hard population |
| `Ladder.OneClassInputs` | One class, with the lower bound for rung 2 read without labels |
| `Ladder.OneClassParams` | One set of parameters for both easy populations |
| `Ladder.RandomFolds` | Random assignment to folds |
| `Ladder.RungsApart` | Keeping the final models is strictly cheaper than keeping the losses |

## Reciprocity

The covariance that the textbook error bar omits: the slope of the shared-rows curve times reciprocity, its sharp bound by one correlation, arbitrary resampling schemes, and one more fit planned in advance, with the exact excess of its estimate, a bound on how often its interval misses, and a smaller estimate from a concave bound.

| module | content |
|---|---|
| `Reciprocity.Attain` | Every vector of order shares is attained by a learner with losses in `[0,1]` |
| `Reciprocity.Attained` | The curve and the reciprocal product of the sign learner |
| `Reciprocity.Average` | Averages over sets of rows |
| `Reciprocity.Blocks` | Data rows in blocks |
| `Reciprocity.Bridge` | The curve as a covariance, and other links between the plain statements and the definitions of this development |
| `Reciprocity.CoupledCurve` | Pairs of fits that depend on each other in any way |
| `Reciprocity.CoupledDesign` | The average over a random design |
| `Reciprocity.CoupledReadings` | What is read from fits that depend on each other in any way |
| `Reciprocity.CoupledSeed` | Random maps with the same law |
| `Reciprocity.Curve` | The overlap curve is convex, with nonnegative differences of every order |
| `Reciprocity.Drop` | Removing rows from a training set |
| `Reciprocity.Envelope` | The curve in terms of the shares of the orders, and concave majorants |
| `Reciprocity.EnvelopeReading` | The variance reading of a level envelope |
| `Reciprocity.Folds` | K-fold cross-validation: the variance is a within part and a cross part |
| `Reciprocity.HeadlineAttained` | Headline: the bound by one correlation cannot be improved |
| `Reciprocity.HeadlineCeiling` | Headline: a ceiling for the omitted covariance that depends on the number of folds alone |
| `Reciprocity.HeadlineCoupled` | Headline: rows that are only trained on, any second split, any dependence between the fits |
| `Reciprocity.HeadlineCurve` | Headline: the covariance of two models as a function of the number of shared rows |
| `Reciprocity.HeadlineDifference` | Headline: one more fit for the difference of two learners |
| `Reciprocity.HeadlineEnvelope` | Headline: one correlation bounds the omitted covariance |
| `Reciprocity.HeadlineEnvelopeReading` | Headline: the envelope reading of one more fit, sample by sample and in the mean |
| `Reciprocity.HeadlineEnvelopeShort` | Headline: without a condition on the spread of the readings the envelope reading can be too short |
| `Reciprocity.HeadlineLimit` | Headline: the bound on the omitted covariance for large folds |
| `Reciprocity.HeadlineOwnAnySplit` | Headline: any second split |
| `Reciprocity.HeadlineOwnEnvelope` | Headline: one correlation bounds the omitted covariance when every fit draws its own randomness |
| `Reciprocity.HeadlineOwnLimit` | Headline: the bound for large folds when every fit draws its own randomness |
| `Reciprocity.HeadlineOwnRefit` | Headline: one planned refit when every fit draws its own randomness |
| `Reciprocity.HeadlineOwnSlope` | Headline: slope times reciprocity when every fit draws its own randomness |
| `Reciprocity.HeadlineOwnSwap` | Headline: a second split when every fit draws its own randomness |
| `Reciprocity.HeadlineReadingCovers` | Headline: from a reading that is large enough on average to an interval that rarely misses |
| `Reciprocity.HeadlineRefit` | Headline: one planned refit without some rows never makes the error bar too short on average |
| `Reciprocity.HeadlineRowEnvelope` | Headline: the omitted covariance when the randomness is attached to rows |
| `Reciprocity.HeadlineRowRefit` | Headline: one planned refit when the randomness is attached to rows |
| `Reciprocity.HeadlineRowSplit` | Headline: any second split when the randomness is attached to rows |
| `Reciprocity.HeadlineSameDraws` | Headline: the same places of the training list are drawn in every fit |
| `Reciprocity.HeadlineScheme` | Headline: the variance of any resampling scheme |
| `Reciprocity.HeadlineSecondRound` | Headline: a second round of cross-validation |
| `Reciprocity.HeadlineSharedState` | Headline: one random state for all fits |
| `Reciprocity.HeadlineSlope` | Headline: the omitted covariance is slope times reciprocity |
| `Reciprocity.HeadlineSurplus` | Headline: how much too long the error bar with one more fit is on average |
| `Reciprocity.HeadlineSwap` | Headline: one more fit from a second split never makes the error bar too short on average |
| `Reciprocity.Influence` | What one training row does to the loss at another row |
| `Reciprocity.Learner` | A learner with a seed, and the covariance of two models that share training rows |
| `Reciprocity.LevelEnvelope` | The level envelope of `K`-fold cross-validation with a balanced second split |
| `Reciprocity.LimitCurve` | The envelope for large folds |
| `Reciprocity.LimitEnvelope` | For large folds the envelope lies below the limit curve, up to a small uniform error |
| `Reciprocity.LimitPoints` | The points of the envelope for large folds |
| `Reciprocity.Majorant` | The least concave majorant of finitely many points |
| `Reciprocity.Mix` | Common parts of the two readings |
| `Reciprocity.OwnCurve` | The curve of two fits that share rows but not the fresh randomness |
| `Reciprocity.OwnFolds` | Cross-validation when every fit draws its own randomness |
| `Reciprocity.OwnMean` | Averaging over the fresh seed |
| `Reciprocity.OwnReadings` | Error bars when every fit draws its own randomness |
| `Reciprocity.OwnSeed` | Fits that draw their own randomness |
| `Reciprocity.Pair` | Two scored rows that lie in each other's training sets |
| `Reciprocity.Pull` | Size and reciprocity of the pull of one training row |
| `Reciprocity.ReadingCovers` | From a reading that is seldom too small to an interval that seldom misses |
| `Reciprocity.Readings` | What one more fit reads |
| `Reciprocity.Resample` | Any resampling scheme has its variance on the overlap curve |
| `Reciprocity.RowCurve` | Bounds along the curve of a learner with randomness attached to rows |
| `Reciprocity.RowFolds` | Cross-validation with randomness attached to rows |
| `Reciprocity.RowList` | Shared randomness that refers to places in the training list |
| `Reciprocity.RowReadings` | What the error bar reads when the randomness is attached to rows |
| `Reciprocity.RowSeed` | Randomness attached to rows |
| `Reciprocity.RowShares` | The orders of a learner with randomness attached to rows |
| `Reciprocity.Rows` | Rows that a model has not been trained on |
| `Reciprocity.SignLearner` | A learner for every vector of order shares |
| `Reciprocity.SignSums` | Two folds of four fair signs: the readings as finite sums |
| `Reciprocity.SurplusMeans` | The parts for fits that draw their own randomness |
| `Reciprocity.SurplusOrder` | The part of the centred loss that involves exactly `j` training rows |
| `Reciprocity.SurplusParts` | The mean centred loss given some of the training rows |
| `Reciprocity.SurplusSplit` | The parts add up to the centred loss, and each has mean zero over each of its rows |
| `Reciprocity.SurplusSwap` | Two models that may train on each other's scored row |
| `Reciprocity.SurplusTerms` | Alternating sums over subsets of training rows |
| `Reciprocity.SurplusTotal` | The excess of the reading as a sum over the number of training rows that a part involves |

## DoubleDifference

Two models that are scored on common test rows show the covariance of their errors: an exactly unbiased variance estimate for every plan in which any two models share two test rows, and error bars for repeated cross-validation that are read from its own losses and are never too short on average; what the corrected `t` interval reads.

| module | content |
|---|---|
| `DoubleDifference.Assemble` | Putting the readings of repeated cross-validation together |
| `DoubleDifference.Centre` | Doubly centred tables |
| `DoubleDifference.CorrectedT` | The corrected t interval of repeated cross-validation |
| `DoubleDifference.Gamma` | The mean of the quadratic form of the losses |
| `DoubleDifference.HeadlineAnyFolds` | Headline: the error bar of repeated cross-validation for any folds of one size |
| `DoubleDifference.HeadlineCorrectedT` | Headline: what the corrected t interval of repeated cross-validation reads |
| `DoubleDifference.HeadlineLeastNoise` | Headline: the quadratic form with the two weights is the least noisy one of its class |
| `DoubleDifference.HeadlineLedger` | Headline: the parts of the variance of repeated cross-validation, and what the readings read |
| `DoubleDifference.HeadlineManyModels` | Headline: an exactly unbiased variance for every plan in which each two models share two test rows |
| `DoubleDifference.HeadlineRepeatedFolds` | Headline: repeated cross-validation reads its own variance |
| `DoubleDifference.HeadlineSameReading` | Headline: for two rounds the quadratic form is the double difference |
| `DoubleDifference.HeadlineTable` | Headline: repeated cross-validation, the error bar from two-way tables |
| `DoubleDifference.HeadlineTableForm` | Headline: the double difference is a two-way table |
| `DoubleDifference.HeadlineTableOwnSeeds` | Headline: the error bar from two-way tables when every fit draws its own randomness |
| `DoubleDifference.HeadlineTwoModels` | Headline: two models that share two test rows show the covariance of their errors |
| `DoubleDifference.HeadlineTwoRounds` | Headline: two rounds, the double difference of the losses |
| `DoubleDifference.HeadlineUnbiasedForms` | Headline: a whole class of quadratic forms of the losses is unbiased for the reciprocal covariance |
| `DoubleDifference.HeadlineWeights` | Headline: the two weights of the quadratic form exist and are unique |
| `DoubleDifference.Moments` | Readings from the mean products of the centred losses |
| `DoubleDifference.Noise` | Quadratic forms of independent noise |
| `DoubleDifference.OwnRounds` | Repeated cross-validation when every fit draws its own seed |
| `DoubleDifference.Perm` | Relabelling the rows |
| `DoubleDifference.Plan` | Balanced plans |
| `DoubleDifference.Quad` | The quadratic form |
| `DoubleDifference.Reading` | The double difference |
| `DoubleDifference.Rounds` | Repeated cross-validation with a balanced plan: the variance |
| `DoubleDifference.Table` | The two-way table of the loss differences |
| `DoubleDifference.Uneven` | Plans that need not be balanced |
| `DoubleDifference.UnevenBar` | The error bar for a plan that need not be balanced, in the words of the library |
| `DoubleDifference.UnevenTable` | Readings for a plan that need not be balanced |
| `DoubleDifference.UnevenTotal` | The error bar for a plan that need not be balanced |
| `DoubleDifference.Unseen` | Losses of an arbitrary model at rows it was not trained on |
| `DoubleDifference.Weights` | The two weights of the quadratic form |

## LengthBound

The mean length of an error bar that may use one more fit: a lower bound for one member of a class from the miss probability under another member, reduced to conditions on the covariance matrices of two jointly normal observations, which are verified for two explicit matrices.

| module | content |
|---|---|
| `LengthBound.Covariance` | The log density of one centred normal law with respect to another |
| `LengthBound.Envelope` | A quartic below the envelope |
| `LengthBound.EvenAlgebra` | Traces of powers under an intertwining, and matrices on ten folds |
| `LengthBound.EvenClasses` | The 2,200 observations, by class and fold |
| `LengthBound.EvenCurve` | Three numbers of the tree curve |
| `LengthBound.EvenEntries` | The numbers of the two pairs of three by three matrices: entries |
| `LengthBound.EvenEntropy` | The relative entropy, with multiplicities |
| `LengthBound.EvenMatrix` | From 2,200 dimensions to three |
| `LengthBound.EvenNumbers` | The numbers of the two pairs of three by three matrices: traces |
| `LengthBound.HeadlineCovariance` | Headline: the reduction for two jointly normal learners, stated for covariance matrices |
| `LengthBound.HeadlineEven` | Headline: an average half-width of 2.06 when the extra fold takes twenty rows from every fold |
| `LengthBound.HeadlineReduction` | Headline: an error bar that seldom misses for one member of a class is long on average for another |
| `LengthBound.Placement` | Random placements, and a quartic below the envelope |
| `LengthBound.Reduction` | An error bar that rarely misses under `P₁` is long on average under `P₀` |
| `LengthBound.Regression` | The law of the error given the observation |
| `LengthBound.Scaled` | The reduction at any conditional standard deviation |
| `LengthBound.Spectrum` | The cumulants of a weighted sum of squares of independent normal variables |

## WorstCase

The largest covariance between the folds, in the limit of many rows, that one or two readings from models with common training rows allow.

| module | content |
|---|---|
| `WorstCase.Crossing` | Two neighbouring zeros and a growing difference |
| `WorstCase.HeadlineWorstCase` | Headline: the largest between-fold covariance that one or two readings allow |
| `WorstCase.Limits` | A lower limit and an upper limit: all cases |
| `WorstCase.OnePoint` | One reading |
| `WorstCase.TwoPoints` | Two readings |

## Secret

One training objective is withheld: the full price remains although all models, all losses and all other derivatives are released, and it disappears on the same training problems once that step is returned.

| module | content |
|---|---|
| `Secret.Basic` | Measurability and change-of-mean lemmas shared by all blocks |
| `Secret.ClassParts` | The class block from two independent pieces: growth of derivatives and moments of the read-out |
| `Secret.Coef` | Output weights as linear functions of the hidden normals, and their covariances |
| `Secret.ConjBlock` | Raw data as an image of standard normals, and the conjugacy block |
| `Secret.CovBlock` | The covariance block |
| `Secret.CovMain` | The covariance comparison for one good set of raw data |
| `Secret.Cross` | Covariance of the error with a direction of the output weights |
| `Secret.CrossBlock` | The off-diagonal terms of the error variance |
| `Secret.CrossCalc` | Families of random variables: moments bounded uniformly, and mean squares that vanish |
| `Secret.CrossCov` | Covariance formula for two different data sets |
| `Secret.CrossExp` | Covariances of the block errors given the raw data: expansion and limits |
| `Secret.CrossFam` | Normalised inner products: uniform moments and limits in mean square |
| `Secret.CrossGlue` | The off-diagonal terms: from covariances to the average over the hidden constants |
| `Secret.CrossLaw` | Two samples with a common mean as rows of one Gaussian matrix |
| `Secret.CrossMom` | Moments of the rows `X_a = aᵀ Z` of a Gaussian matrix `Z` |
| `Secret.CrossProbe` | The masked term: `\|M_k ξ̄_k\|² / (κ d)` has bounded moments |
| `Secret.CrossQuad` | Averages of products of two linear forms in hidden normals |
| `Secret.CrossWick` | The off-diagonal terms: mean square over the hidden constants for fixed parameters |
| `Secret.CrossWts` | The vectors of the construction as rows of one Gaussian matrix: weights and inner products |
| `Secret.Defs` | A training objective kept secret at one step: definitions |
| `Secret.DerivBlock` | Derivatives of the training objective grow polynomially, free of the dimension |
| `Secret.DiagBlock` | Diagonal terms of the error variance |
| `Secret.DropSmall` | The small terms of the output weights |
| `Secret.Field` | The price: a set that covers on the hard family is long on the easy family |
| `Secret.Geo` | The vectors of the construction in terms of the block averages `g_m` |
| `Secret.Glue` | The law block from its four pieces (linear margin loss) |
| `Secret.GramBd` | Size of the Gram expressions and of the error direction |
| `Secret.GramForm` | Inner products of the vectors of the construction as functions of the Gram numbers |
| `Secret.HatLaw` | The two laws of the covariance block as images of standard normals |
| `Secret.Iface` | A training objective kept secret at one step: the blocks of the proof |
| `Secret.Low` | What a unit of variance on the easy family says about a direction |
| `Secret.Main` | A training objective kept secret at one step: the theorem from its blocks |
| `Secret.Mix` | Mixtures whose components are mostly close |
| `Secret.MomTools` | Tools for moment bounds |
| `Secret.MomentGlue` | The moment block for the linear margin loss from its three pieces: the derivation |
| `Secret.MomentIds` | Exact formulas for the two variances of the linear margin loss |
| `Secret.MomentParts` | The moment block for the linear margin loss from three independent pieces |
| `Secret.NormBlock` | Most hidden constants have bounded norms, uniformly in the dimension |
| `Secret.NormHeight` | Tail of the injective norm of a Gaussian tensor: exchange of integrals and choice of height |
| `Secret.NormSup` | A multilinear form is large on a ball of fixed relative size around a near maximiser |
| `Secret.NormTail` | Dimension-free tail of the injective norm of a Gaussian tensor |
| `Secret.PostBlock` | The posterior block |
| `Secret.PostFibre` | The posterior comparison given all hidden constants but one matrix |
| `Secret.PostFix` | The posterior comparison with everything but one hidden matrix held fixed |
| `Secret.PostMom` | Second moments of the bilinear forms in the posterior comparison |
| `Secret.PostOne` | Comparison of two normal errors on the line |
| `Secret.PostRepl` | Splitting off the first hidden matrix |
| `Secret.PostRot` | A hidden normal matrix shifted along an independent normal vector |
| `Secret.Price` | Width lower bound on likely subsets of a prior |
| `Secret.Probe` | Every block average is a short direction relative to the easy-family covariance |
| `Secret.RankOne` | The covariance difference as a sum of rank-one terms |
| `Secret.RawBlock` | Most raw data are good |
| `Secret.RawGram` | Raw data: Gram matrix of the block sums and size of the probes |
| `Secret.RawHeld` | Raw data: held-out directions seen by the training folds |
| `Secret.RawLaw` | Raw data as an image of two independent standard normal vectors, and second moments of sums over coordinates |
| `Secret.RawMom` | Moments of the raw data |
| `Secret.RawResid` | Raw data: the probes reproduce the block sums |
| `Secret.RawRows` | Weighted sums of the raw data as families of linear forms, and their second moments |
| `Secret.ReadMoment` | Moments of the read-out, with constants free of the fold size |
| `Secret.ReadSq` | Pointwise bounds for the read-out |
| `Secret.ReadoutBlock` | The tangent table of the interval theorem is one measurable function of the record |
| `Secret.RecGrad` | Gradient of the training objective at a point whose output block is zero |
| `Secret.RecordBlock` | The released record is one public function of the raw data and the final output weights |
| `Secret.RelCov` | Total variation of two centred Gaussian vectors from a relative covariance bound |
| `Secret.Rep` | Output weights and error as linear functions of the hidden normals |
| `Secret.Rest` | A training objective kept secret at one step: the theorem for the linear margin loss |
| `Secret.SizeBlock` | The size block: the output weights have length close to one |
| `Secret.SizeMain` | Size of the tensor part of the output weights |
| `Secret.Spell` | A training objective kept secret at one step: every definition written out |
| `Secret.Textbook` | Coverage of the textbook interval when the evaluation loss is unbounded |
| `Secret.VarErr` | The error variance on the hard family for one good set of raw data |
| `Secret.VarLim` | Limit of the error variance on the hard family |

## PubRecord

Comparing two training runs from public records.

| module | content |
|---|---|
| `PubRecord.All` | All modules on public records |
| `PubRecord.Attain` | Every pair of matrices in the inequality is attained |
| `PubRecord.Bi` | Two different training rules on two independent samples |
| `PubRecord.BiHyp` | Two different rules side by side satisfy the hypotheses |
| `PubRecord.BiNear` | Balancing, and the numbers of the stronger hard pair |
| `PubRecord.BiPair` | The hard pair in which each run is correct on its own |
| `PubRecord.BiStat` | Variances for two different rules side by side |
| `PubRecord.Board` | A leaderboard: every comparison is covered simultaneously |
| `PubRecord.Cap` | The largest true variance of a difference, given the individual standard errors |
| `PubRecord.CapAll` | The shortest interval from existing records, for every correlation |
| `PubRecord.CapPub` | This interval cannot be shortened |
| `PubRecord.CapRead` | An interval computable from two loss columns and two standard errors |
| `PubRecord.Close` | The loss tables on the hard and the easy population almost agree |
| `PubRecord.Corr` | Within-fold covariance and correlation of the losses of two runs |
| `PubRecord.Curve` | The exact price curve |
| `PubRecord.Dbl` | One training rule on two independent samples |
| `PubRecord.DblHyp` | Two independent samples side by side satisfy the hypotheses |
| `PubRecord.DblNear` | The hard pair with two learners: its numbers |
| `PubRecord.DblPair` | The hard pair with two learners |
| `PubRecord.Fam` | Any number of runs: the attainable pairs of matrices |
| `PubRecord.Five` | Numbers for five folds |
| `PubRecord.Flat` | Mixing the mirrored block with a flat one |
| `PubRecord.HeadlineIntegrable` | The price-of-the-table headline, with integrability of the widths in the conclusion |
| `PubRecord.Lin` | An exactly linear Gaussian block |
| `PubRecord.LowerTV` | Lower bound for one column, with the distance of the loss tables |
| `PubRecord.Main` | The theorem on public records |
| `PubRecord.MainAll` | One theorem for all correlations |
| `PubRecord.MainOwn` | Both individual error bars are correct, and the difference still costs the factor |
| `PubRecord.MirCov` | Total variation between the mirrored and the flat table |
| `PubRecord.MirDuo` | The mirrored rule as a hard pair |
| `PubRecord.MirFluc` | The mirrored table: covariance block |
| `PubRecord.MirLaw` | The mirrored population |
| `PubRecord.MirTab` | The mirrored table |
| `PubRecord.MixC` | Loss columns that are independent noise become part of the seed |
| `PubRecord.MixGen` | Lower bound for two independent samples side by side |
| `PubRecord.MixLower` | The ratio `C/D` takes every value in `(0, c]` |
| `PubRecord.MixPath` | Lower bound after mixing in a flat block: all steps of both runs |
| `PubRecord.MixPay` | Lower bound after mixing in a flat block: the loss table |
| `PubRecord.Noise` | Published standard errors with secret noise |
| `PubRecord.NoiseRec` | Standard errors computed from the record and published with noise |
| `PubRecord.OneDiff` | One training step: comparing two runs costs `√2` |
| `PubRecord.OnePrice` | Exact factors for the comparison of two runs |
| `PubRecord.Own` | Public records: the individual textbook intervals are correct |
| `PubRecord.OwnAll` | Public records with an arbitrary correlation of the losses |
| `PubRecord.OwnCover` | The textbook interval covers where true variance and within-fold variance agree |
| `PubRecord.OwnPrice` | Largest error of the textbook interval for a difference, as a function of the correlation |
| `PubRecord.Part1` | Public records: individual standard errors do not suffice |
| `PubRecord.PathTv` | Total variation for the whole path of losses |
| `PubRecord.Pub` | Public records: the terms used in the statements |
| `PubRecord.Publish` | Published standard errors with finitely many digits |
| `PubRecord.PublishRec` | Publishing a standard error against publishing the record |
| `PubRecord.Read` | Two public records suffice for the difference of two runs |
| `PubRecord.ReadIntegrable` | Two published records, with the integrability of every integrand in the conclusion |
| `PubRecord.Rec` | A public record with `2Kh` additional numbers per run |
| `PubRecord.RecordWidth` | Width of the interval read from two records, relative to the ideal width, in mean |
| `PubRecord.Reduce` | Reduction from two columns to one |
| `PubRecord.Reduce2` | Reduction of the stronger hard pair to one column |
| `PubRecord.Smuggle` | A consistent standard error with unlimited digits can carry the whole record |
| `PubRecord.Stat` | Variances for two independent samples side by side |
| `PubRecord.SymUp` | Matching upper bound from two loss columns |
| `PubRecord.TangG` | The tangent trajectory after the embedding |
| `PubRecord.TangM` | Tangent readings under the embedding of linear multistep methods |
| `PubRecord.TangP` | Tangents of two runs side by side |
| `PubRecord.TangQ` | The table of the difference is the difference of the tables |
| `PubRecord.Tv` | Total variation and independent factors |
| `PubRecord.TwoFoldBridge` | One interval, two ways of writing it |
| `PubRecord.Widen` | Enlarging the table of constants |
| `PubRecord.Wit` | A valid interval that reads only the public record exists |

## OpenPrice

Two gradient steps of a public deterministic rule on a small network: the price when all labels and all held-out predictions are kept.

| module | content |
|---|---|
| `OpenPrice.Choice` | Choice of the step size, of the starting point and of the constants of the hard family |
| `OpenPrice.ClosedForm` | Two steps of gradient descent in closed form |
| `OpenPrice.Counts` | The closed form in terms of the counts of sign patterns |
| `OpenPrice.Cov` | The covariance matrix of the limit at `ε = 0` |
| `OpenPrice.Defs` | The open rule: definitions and the closed form shared by the two halves of the proof |
| `OpenPrice.Easy` | The easy family |
| `OpenPrice.GaussLaw` | Gaussian laws given by their inner products, and the central limit theorem for sums over columns |
| `OpenPrice.Grad` | The gradient of the training loss and one step of gradient descent, coordinate by coordinate |
| `OpenPrice.Labels` | The analyst sees all labels and all held-out predictions: reduction to the table of held-out residuals |
| `OpenPrice.Limit` | The textbook interval on both families, and many data points |
| `OpenPrice.LimitTV` | The limit theorem: with many noise features the hard population looks like the easy one |
| `OpenPrice.Main` | Averaging over the location, and the theorem for a fixed number of data points |
| `OpenPrice.Moments` | Second moments of the centred losses on the hard family |
| `OpenPrice.Poly` | Constants, the statement of the limit theorem, and the closed form as a polynomial |
| `OpenPrice.Pops` | The populations, the law of a sample and the risks of the trained models |
| `OpenPrice.Restate` | The theorems once more with every definition written out |
| `OpenPrice.UniformPerturb` | Small perturbations of the identity in total variation, uniformly over a compact set of parameters |

## OpenInterp

A two-layer network trained by gradient flow to zero training error: the price when all labels and the whole table of predictions of the fold models are kept.

| module | content |
|---|---|
| `OpenInterp.ChooseI` | Choice of the constants |
| `OpenInterp.ConstI` | Admissible constants: part C of the proof |
| `OpenInterp.CovI` | The covariance matrix of the limit experiment |
| `OpenInterp.Defs` | Training to zero error: definitions shared by the three parts of the proof |
| `OpenInterp.EasyEq` | The easy family: the interpolation equations in terms of the counts of sign patterns |
| `OpenInterp.EasyLimit` | The easy family for many features |
| `OpenInterp.EasySmooth` | The easy family: the solution depends smoothly on the shares and on the right-hand side |
| `OpenInterp.FinalI` | The theorem on training to zero error |
| `OpenInterp.FitE` | Predictions and risks after training to zero error: the easy family |
| `OpenInterp.FitH` | Predictions and risks after training to zero error: general form, and the hard family |
| `OpenInterp.Flow` | Gradient flow of the trainable parameters |
| `OpenInterp.HardEq` | The hard family: the interpolation equations in terms of the counts of sign patterns |
| `OpenInterp.HardLimit` | The hard family for many features: joint law of held-out residuals and target |
| `OpenInterp.HardMeas` | The hard family: measurability |
| `OpenInterp.HardPiv` | The hard family for many features: centred losses at a fixed location |
| `OpenInterp.HardSmooth` | The hard family: smoothness at `ε = 0` and the linear limit |
| `OpenInterp.Iface` | Interfaces between the parts of the proof |
| `OpenInterp.LabelsI` | The analyst sees all labels and the whole `K × n` table of predictions: reduction to the held-out residuals |
| `OpenInterp.LawI` | The law of a sample as an image of labels, normal numbers and coins |
| `OpenInterp.LowerI` | Every confidence set computed from all labels and all predictions pays |
| `OpenInterp.MainI` | Assembly: the theorem on training to zero error from the facts about training, limits and constants |
| `OpenInterp.NumI` | Values of the factor |
| `OpenInterp.Ode` | Flows of strongly monotone vector fields |
| `OpenInterp.PatI` | With many columns every sign pattern occurs; maps that are only used on the good event are measurable |
| `OpenInterp.PerturbLoc` | Small perturbations of the identity in total variation: only local smoothness is needed |
| `OpenInterp.RatioI` | The factor for many data points |
| `OpenInterp.RefI` | The limit experiment is the reference experiment |
| `OpenInterp.RestateI` | The theorem on training to zero error once more, with every definition written out |
| `OpenInterp.Signs` | Averages over uniform signs |
| `OpenInterp.Sol` | The interpolation equations: existence, uniqueness and continuity of the solution |
| `OpenInterp.UsualI` | The usual interval `R̂ ± t √(D̂/n)` after training to zero error, on both families |

## NetPrice

The price for one training step of a network, and for methods that see the whole sample.

| module | content |
|---|---|
| `NetPrice.Core` | Lower bound for widths at finite fold size |
| `NetPrice.Cross` | The easy side: the cross-fold covariance is `O(1/L)` |
| `NetPrice.Feat` | Linear score tables on the hard and the easy side |
| `NetPrice.Feat2` | The score table on the hard side against an explicit Gaussian table |
| `NetPrice.Fixed` | A fixed table of constants: the price is exactly `√2` |
| `NetPrice.Flat` | Loss, risk and conditional variance in flat coordinates |
| `NetPrice.Full` | Methods that see the whole sample |
| `NetPrice.Gram` | Total variation of finitely many inner products with a Gaussian vector |
| `NetPrice.Gs` | Independent standard normals over an arbitrary finite index set |
| `NetPrice.HS` | Averaged cross-covariance of two readouts |
| `NetPrice.Headline` | The price of discarding the training run, for one-step training |
| `NetPrice.Hyp` | Both populations satisfy the hypotheses with one table of constants |
| `NetPrice.Law` | Joint law of table and target on both populations |
| `NetPrice.Least` | Methods that see the whole sample cannot be shorter |
| `NetPrice.Lower` | Lower bound: reading only the loss table costs at least `√2` |
| `NetPrice.Mix` | Exchanging points one at a time, and a Bessel inequality |
| `NetPrice.Mom` | Second moments used in the comparison |
| `NetPrice.One` | One training step: expansion in the training points |
| `NetPrice.OneMain` | One training step: `C ≤ D + O(n^{-1/2+ε})` |
| `NetPrice.Pairs` | Measure-theoretic tools for the upper bound |
| `NetPrice.Robust` | The price does not depend on the choice of the constants |
| `NetPrice.Rule` | The training rule and the two populations (one step) |
| `NetPrice.Scale` | Total variation under coordinatewise rescaling of a Gaussian vector |
| `NetPrice.Sets` | Methods that see the whole sample: arbitrary measurable confidence sets |
| `NetPrice.Size` | Sizes of the fold weights and intercepts |
| `NetPrice.Stat` | Lower bound for the true variance, upper bound for `D`, distance of the risk from the target |
| `NetPrice.Sym` | Training that is symmetric in the training points: `√(1+μ_{K,b})` suffices for any number of steps |
| `NetPrice.Table` | The Gaussian surrogate table |
| `NetPrice.Trig` | Integrals of sine and cosine of Gaussian linear forms |
| `NetPrice.Two` | Two kinds of information, one yardstick: `√2` and `1` |
| `NetPrice.Upper` | Upper bound: a widened interval covers uniformly on the class |
| `NetPrice.Wish` | Normalised inner products of high-dimensional Gaussian vectors |

## PriceLean

The price for general learners, for ridge regression, gradient descent and mirror descent on linear models; what the loss table alone says about the variance.

| module | content |
|---|---|
| `PriceLean.AffLimit` | Smooth perturbations of the affine ridge model share one pair of populations |
| `PriceLean.AnyRule` | Rules without symmetry, for a fixed exogenous state |
| `PriceLean.AttainLow` | The lower end `C = -D` is attained |
| `PriceLean.AttainUp` | The upper end `C = μ_{K,b} D` is attained |
| `PriceLean.Audit` | Axioms used by the results on learning rules |
| `PriceLean.Aware` | Learners that see the split: the constant is exactly `K-1` |
| `PriceLean.Blind` | Random learners that are blind to the split |
| `PriceLean.BlindCases` | Three classes of learners that are blind to the split |
| `PriceLean.BlindClass` | The asymptotic price for learners with exogenous randomness |
| `PriceLean.Bounded` | Bounded losses |
| `PriceLean.Bridge` | Empirical risk minimisation with a bridge penalty |
| `PriceLean.BridgeCov` | Covariance of the contribution of one feature |
| `PriceLean.BridgeDC` | The bridge learner: exact `D`, `C` and joint law |
| `PriceLean.BridgeDhat` | The exact law of `D̂` on the reference table of a general kernel |
| `PriceLean.BridgeNum` | The constants of the bridge learner |
| `PriceLean.BridgePop` | The bridge learner on a Gaussian population |
| `PriceLean.BridgePrice` | The price for the bridge learner is at least `√(1+c_{K,s})` |
| `PriceLean.BridgeRef` | The Gaussian reference world for a general kernel |
| `PriceLean.CV` | `K`-fold cross-validation and the lower bound for methods that read only the loss table |
| `PriceLean.Class` | The asymptotic price on a class of problems is exactly `√(1+μ_K)` |
| `PriceLean.Cover` | Law of the error, coverage of symmetric intervals, the two-point method |
| `PriceLean.Cross` | The cross-fold covariance is at most one increment of the overlap curve |
| `PriceLean.Dev` | The extremal rule: the error is independent of the deviations of the table |
| `PriceLean.Dhat` | The estimate `D̂` and its consistency for the extremal rule |
| `PriceLean.Disc` | The extremal rule: laws of identifiers and signs, collision probability |
| `PriceLean.Exact` | Exact constants, and unbiasedness of `D̂` |
| `PriceLean.ExactPair` | One learner and two populations with the same law of the loss table: assembly |
| `PriceLean.ExactTable` | Two populations with exactly the same law of the loss table |
| `PriceLean.ExactWeights` | A seed that makes two mixtures equal |
| `PriceLean.Final` | The price of reading only the loss table |
| `PriceLean.Gate` | The conditions of the class cannot be dropped |
| `PriceLean.Gauss` | Linear forms in independent standard normal coordinates |
| `PriceLean.GaussReg` | Natural learners on Gaussian data: genuine integrals |
| `PriceLean.GenClt` | Contributions of many independent features are asymptotically Gaussian |
| `PriceLean.GradDesc` | Linear models trained by gradient descent |
| `PriceLean.Gram` | The extremal rule: inner products of coefficient vectors |
| `PriceLean.HeadlineAnyEstimate` | Headline: without another fit, every nonnegative variance estimate has to be widened by `1 + μ` |
| `PriceLean.HeadlineLeaveOneOut` | Headline: for leave-one-out, one law of the loss table and every value of the omitted covariance |
| `PriceLean.HeadlineNoSeed` | Headline: no seed, any fold size, one law of the loss table and a range of omitted covariances |
| `PriceLean.HeadlineSameTable` | Headline: for every fold size, one learner and two populations with the same loss table and different omitted covariances |
| `PriceLean.HeadlineTable` | Headline: what the loss table alone says about the variance of cross-validation |
| `PriceLean.HeadlineZeroOne` | Headline: zero-one losses, any fold size, no randomness, one law of the loss table and two omitted covariances |
| `PriceLean.Held` | Learners with an exogenous state |
| `PriceLean.Ideal` | Ideal models: linear terms and a power kernel |
| `PriceLean.IdealPair` | Perturbations of ideal models |
| `PriceLean.Informed` | More information and more loss tables do not help |
| `PriceLean.Inj` | Invariance under relabelling, integration over the test point first |
| `PriceLean.Interval` | The lower bound for widths of intervals |
| `PriceLean.LaplaceNoise` | Double exponential noise: a shift changes every probability by a bounded factor |
| `PriceLean.LeaveOneOut` | Leave-one-out: normal rows with a sign |
| `PriceLean.Limit` | The limit of the widening factor |
| `PriceLean.LimitPair` | Learners that are almost affine: a pair of populations |
| `PriceLean.LinSquare` | Linear models with the squared loss |
| `PriceLean.Many` | Additional loss tables do not help |
| `PriceLean.Member` | Parameters of the members of the family |
| `PriceLean.Memo` | The full loss matrix, training losses included, does not help |
| `PriceLean.MemoClass` | Methods that see the full loss matrix: the asymptotic price |
| `PriceLean.Mirror` | Linear models trained by mirror descent |
| `PriceLean.MirrorAcc` | The hard instances are classified almost perfectly |
| `PriceLean.MirrorClass` | Classes of learners and populations: general cross-fold covariance |
| `PriceLean.MirrorCoord` | Mirror descent on a Gaussian population |
| `PriceLean.MirrorPrice` | The price for mirror descent |
| `PriceLean.Mix` | Total variation: mixtures and a common kernel |
| `PriceLean.Moment` | Polynomials in Gaussian coordinates: integrability, Stein's identity, moments |
| `PriceLean.Moments` | The extremal rule: exact values of `D`, `C` and the mean risk |
| `PriceLean.Mu` | The constant `μ_{K,b}` |
| `PriceLean.MuLimit` | Product formula and limit of `μ_{K,b}` |
| `PriceLean.MuShape` | The shape of `μ_{K,b}`: two folds, leave-one-out, monotonicity |
| `PriceLean.Near` | The extremal rule: distance to the Gaussian reference law |
| `PriceLean.NoSeed` | One law of the loss table and many omitted covariances, without a seed |
| `PriceLean.NoisyPair` | The extremal rule with noise and with a scale |
| `PriceLean.NoisyTable` | Independent noise makes the laws of two loss tables comparable event by event |
| `PriceLean.Normal` | Standard normal distribution function, quantiles, and the normal mass of a set of given length |
| `PriceLean.OnePage` | One page: definitions and statements, from Mathlib only |
| `PriceLean.OnePageMirror` | One page on mirror descent |
| `PriceLean.OnePageMirrorProof` | Proofs of the statements in `OnePageMirror` |
| `PriceLean.OnePageProof` | Proofs of the statements in `OnePage` |
| `PriceLean.OnePageRidge` | One page on ridge regression |
| `PriceLean.OnePageRidgeProof` | Proofs of the statements in `OnePageRidge` |
| `PriceLean.OnePageTwoClass` | One page on ridge regression and gradient descent for two classes |
| `PriceLean.OnePageTwoClassProof` | Proofs of the statements in `OnePageTwoClass` |
| `PriceLean.Overlap` | The overlap curve and its finite differences |
| `PriceLean.PairClass` | Classes of learners and populations: the price is at least `√2` |
| `PriceLean.PairGap` | From a hard pair to confidence intervals |
| `PriceLean.Perturb` | Small perturbations of the identity in total variation |
| `PriceLean.Pivot` | Exact coverage of the textbook interval at every sample size |
| `PriceLean.Pop` | The extremal rule: population, measurability, exact fold risks |
| `PriceLean.RefDhat` | The exact law of `D̂` on the reference table |
| `PriceLean.Ridge` | Empirical risk minimisation with an affine loss and a quadratic penalty |
| `PriceLean.RidgeClass` | The asymptotic price within ridge regression |
| `PriceLean.RidgeClt` | Quadratic forms of many independent features are asymptotically Gaussian |
| `PriceLean.RidgeDC` | The ridge-type learner on an arbitrary population: `D` and `C` |
| `PriceLean.RidgeExact` | Ridge penalty with an affine loss: the least factor is exactly `√2` |
| `PriceLean.RidgeKnown` | When the learner is known: the price is given by its own constant |
| `PriceLean.RidgePop` | A Gaussian population for the ridge-type learner |
| `PriceLean.RidgePrice` | The price for the ridge-type learner is at least `√2` |
| `PriceLean.RidgeRef` | The Gaussian reference world |
| `PriceLean.Rule` | The extremal rule: definition |
| `PriceLean.SameTable` | Two learners with one law of the loss table, for leave-one-out |
| `PriceLean.Sample` | The extremal rule: law of the sample and linear representation |
| `PriceLean.Second` | The extremal rule: covariances of table and error |
| `PriceLean.Sharp` | The price is exactly `√(1+μ_{K,b})` |
| `PriceLean.Shift` | Total variation: translations and products |
| `PriceLean.Silent` | The textbook interval fails and the table does not show it |
| `PriceLean.Smooth` | Weak convergence plus independent Gaussian noise gives convergence in total variation |
| `PriceLean.Sq` | Ridge regression with the squared loss |
| `PriceLean.SqClass` | A pair of populations for ridge regression at every sample size |
| `PriceLean.SqMap` | Ridge regression with the squared loss tends to the affine model |
| `PriceLean.SqNear` | Convergence in total variation, and of `D` and `C` |
| `PriceLean.SqOut` | Ridge regression with the squared loss: table, target, `D` and `C` |
| `PriceLean.SqPrice` | The price for ridge regression is at least `√2` |
| `PriceLean.TV` | Total variation distance |
| `PriceLean.TableVariance` | Variance estimates that read only the loss table |
| `PriceLean.Tame` | Smooth families with uniform control |
| `PriceLean.Trunc` | Truncation to bounded losses |
| `PriceLean.Two` | Two runs that share part of the coordinates |
| `PriceLean.TwoClass` | Balanced mixtures of two classes |
| `PriceLean.TwoClassPair` | Ridge regression and gradient descent on two-class data |
| `PriceLean.TwoPoint` | A population with two points: `C ≥ 0` |
| `PriceLean.TwoSteps.Corollaries` | Fair coins, even and odd numbers of folds, and sharpness |
| `PriceLean.TwoSteps.Main` | Two steps of gradient descent on a deep linear network attain the covariance bound |
| `PriceLean.TwoSteps.Monomials` | Within-fold variance and cross-fold covariance of a rule whose centred loss is a sum of monomials |
| `PriceLean.TwoSteps.Network` | Two steps of gradient descent on a deep linear network: definitions and closed form |
| `PriceLean.TwoSteps.Proposition` | Two gradient steps of a deep linear network in one statement |
| `PriceLean.TwoSteps.Restate` | The two-step theorem in explicit notation, and once more with every definition written out |
| `PriceLean.TwoSteps.SignPolynomial` | Elementary symmetric polynomials of signs as polynomials in their sum |
| `PriceLean.TwoSteps.Wide` | Networks of any width |
| `PriceLean.Upper` | Two-sided bound for the cross-fold covariance of an arbitrary rule |
| `PriceLean.Widen` | Widened intervals |
| `PriceLean.Width` | The abstract lower bound for widths |
| `PriceLean.Worst` | The worst asymptotic coverage of the textbook interval |
| `PriceLean.ZeroOne` | Zero-one losses: two populations with one law of the loss table |

## BB

The price when all data, all fold models and the final model are public.

| module | content |
|---|---|
| `BB.Affine` | Affine changes of the evaluation loss |
| `BB.Audit` | Axioms used by the results in the black-box setting |
| `BB.Avg` | Averaging over the prior |
| `BB.Bounded` | Normalised losses and losses in `[0,1]` |
| `BB.Circle` | Encoding real losses on the circle group |
| `BB.ClassBB` | Classes of problems in the black-box setting |
| `BB.Conc` | Concentration for single members: residuals |
| `BB.Cover` | Coverage of `R̂ ± w` for typical members |
| `BB.Data` | Distinct identifiers: covariances of the loss table, ideal error and ideal target |
| `BB.Exact` | The asymptotic price in the black-box setting is exactly `√(1+μ_K)` |
| `BB.GaussOne` | Linear forms in independent standard normal coordinates with one index |
| `BB.Hidden` | The hidden loss table and its second moments |
| `BB.Ideal` | The residual table is close to a normal table |
| `BB.Level` | Good members of one layer |
| `BB.Lift` | From identities for the loss table to the whole observation |
| `BB.Lvl` | Members of one layer at a given scale |
| `BB.Master` | The main inequality for given identifiers |
| `BB.Mean` | The main inequality and the lower bound for widths, averaged over the prior |
| `BB.Members` | Members of the family: their own `D` and `C` |
| `BB.Mse` | Concentration for single members: mean squared error |
| `BB.OneLoss` | One fixed evaluation loss for all numbers of folds, fold sizes and levels |
| `BB.Pack` | One layer: environment, two families and the finite-sample lower bound |
| `BB.Pad` | The one-time pad |
| `BB.Plain` | The textbook interval on sequences with `C/D → 0` |
| `BB.Price` | The price in the black-box setting |
| `BB.Protocol` | The black-box protocol: all data, all fold models and the final model are public |
| `BB.Real` | Real labels, real predictions and losses in `[0,1]` |
| `BB.Sharp` | The price in the black-box setting: lower and upper bound |
| `BB.Thm1` | The lower bound for widths in the black-box setting, with explicit constants |
| `BB.Transport` | Change of encoding |
| `BB.Typical` | Typical members: distribution of the error and `D̂` |
| `BB.Wick` | Products of four normal linear forms |
| `BB.World` | Sample law, risks, coverage and width as sums over identifiers |

## ZO

The price for the misclassification loss.

| module | content |
|---|---|
| `ZO.Clt` | Central limit theorem for weighted sums of independent Bernoulli variables |
| `ZO.DC` | `D` and `C` in the ideal world |
| `ZO.DC01` | `D` and `C` of the classification problem |
| `ZO.Exact01` | The asymptotic price for the misclassification loss is exactly `√(1+μ_K)` |
| `ZO.Flat` | Binomial counts with a random success rate |
| `ZO.Haar` | Random code tables on the circle group |
| `ZO.Hard` | Base errors on the hard side: switches indexed by tuples |
| `ZO.Ideal` | The ideal world: coverage on the hard side |
| `ZO.Ideal2` | The ideal world: from the hard side to the easy side |
| `ZO.Iic01` | Bounds for distribution functions |
| `ZO.Main01` | The main inequality for the misclassification loss |
| `ZO.Moments01` | Second moments of independent switches |
| `ZO.Params` | Choice of the parameters |
| `ZO.Price01` | The price for the misclassification loss |
| `ZO.Rule01` | A classification rule without random seed |
| `ZO.Side01` | Sequences of classification problems belong to the class |
| `ZO.Suff01` | Lower bounds for coverage |
| `ZO.Sym` | Permutations inside the folds |
| `ZO.Transfer` | Total variation between the actual law and the ideal law |
| `ZO.Unif` | Uniform convergence of interval probabilities |
| `ZO.World` | The ideal world: base errors and random smoothing |
| `ZO.Wrap01` | The construction as a classification problem |

## BW

The misclassification loss when all data and models are public.

| module | content |
|---|---|
| `BW.Audit` | Axioms used by the results for the misclassification loss |
| `BW.Avg` | Averages over the prior |
| `BW.Bad` | Probability of atypical members |
| `BW.BlackBox01` | The black-box setting for the misclassification loss: statement |
| `BW.ClassBB01` | Black-box interval methods for classification problems |
| `BW.Conc` | Concentration: collisions, risks and averages over members |
| `BW.ExactBB` | The asymptotic black-box price for the misclassification loss is exactly `√(1+μ_K)` |
| `BW.Final01` | The black-box price for the misclassification loss |
| `BW.Grid` | Typical members: finitely many events at once |
| `BW.Level` | One layer: two families, all levels at once |
| `BW.Lift` | The lifting theorem |
| `BW.LiftGen` | Lifting the lower bound: general version |
| `BW.LiftLow` | Lifting the lower bound |
| `BW.Link` | The interface between black-box quantities and the base problem |
| `BW.MeasClf` | Measurability of the classification rule |
| `BW.MemberSide` | Typical members satisfy the conditions of one layer |
| `BW.Plant` | Hiding a given pattern among uniform random patterns |
| `BW.Reduce` | Reduction to intervals that read only the loss table and a seed |
| `BW.Triv` | A trivial problem for small fold sizes |
| `BW.Typical` | Typical members |
| `BW.World` | The black-box world with blocks and decoys |

## Stein

Normal approximation by replacing coordinates; impossibility results for classifiers given by moment rules.

| module | content |
|---|---|
| `Stein.Assemble` | Statements 2 and 4 on moment rules, from limits on the grid of error counts |
| `Stein.Audit` | Axioms used by this library |
| `Stein.BlackBox` | A fixed rule and the centroid rule: the tables overlap, the true variances differ |
| `Stein.Consequences` | Consequences for least squares, and the lower bound of statement 5 |
| `Stein.Correlation` | Lower bound for the correlation between an average and a sign |
| `Stein.Density` | Density of a centred Gaussian vector with a given covariance matrix |
| `Stein.Differences` | Differences under replacement of one or two coordinates |
| `Stein.Explicit` | Normal approximation with explicit bounds on first and second differences |
| `Stein.Fixed` | The fixed rule: its true variance is 1/4 |
| `Stein.FoldTrace` | Second moment of the error counts of one fold |
| `Stein.Gap` | The true variances of the centroid rule and of the fixed rule differ by at least 1/256 |
| `Stein.Gaussian` | Stein's method for the normal distribution: the approximation theorem |
| `Stein.Grid` | Total variation between table laws as a sum over the grid of error counts |
| `Stein.GridLimit` | From convergence of histograms in `L¹` to sums over the grid |
| `Stein.Histogram` | Histograms of laws on a grid: pointwise limits |
| `Stein.Interaction` | Variance of the projected covariance term through second-order interactions |
| `Stein.Local` | From local approximation to relative approximation near the centre |
| `Stein.LogConclusion` | Ridge logistic regression: no table estimator is accurate, given a local lower bound |
| `Stein.LogOverlap` | Ridge logistic regression and the fixed rule share mass, given a lower bound for the counts |
| `Stein.LogScore` | Ridge logistic regression: a formula for the true variance |
| `Stein.Logit` | Ridge logistic regression: tables with equal error counts are equally likely |
| `Stein.Overlap` | Table laws of moment rules share mass (statement 1) |
| `Stein.Path` | Replacing coordinates along an order: the covariance formula |
| `Stein.PilotKernel` | The product formula with the conditional kernel |
| `Stein.PilotLattice` | Counts of errors: a lower bound that does not depend on the dimension |
| `Stein.PilotLatticeLB` | Lower bound for the lattice kernel |
| `Stein.PilotRidge` | Ridge regression in proportional dimension: an identity and second moments |
| `Stein.PilotTable` | Laws of tables: a common lower bound |
| `Stein.Projection` | Conditional form of the normal approximation |
| `Stein.Remainder` | The remainder of the replacement argument |
| `Stein.Replace` | Replacing one coordinate: symmetry of the difference terms |
| `Stein.RidgeConstants` | The constants for ridge regression in proportional dimension |
| `Stein.ScaleLaw` | Least squares under a change of scale: laws of the tables and true variance |
| `Stein.Scaling` | Least squares under a change of scale: directions and losses |
| `Stein.SecBase` | Statements on impossibility for moment rules |
| `Stein.Shared` | A common lower bound for the table laws of all moment rules |
| `Stein.Sign` | Signs and averages of independent normal variables |
| `Stein.TVLimit` | Limit of the total variation, from local approximation |
| `Stein.Transport` | The same table law in two descriptions of the sample |
| `Stein.TwoFolds` | The centroid rule with two folds in dimension one |
| `Stein.VarianceLimit` | Limit of the true variance, from local approximation |
| `Stein.Weak` | Weak convergence of the error counts, from local approximation |
| `Stein.WeakDensity` | Integrals against a Gaussian vector through its density |
| `Stein.WeakGrid` | Sums over the grid converge to integrals against the limit density |
| `Stein.Weight` | Second moments under the grid weights and under the Gaussian limit |

## Bridges

Four small results on tables of retraining differences.

| module | content |
|---|---|
| `Bridges` | Four small results on tables of retraining differences |
| `Bridges.ExchangeBridge` | Exchangeability: surviving cross moments with one training point removed |
| `Bridges.RidgeBridge` | Deleting one point from a ridge regression: the exact formula |
| `Bridges.TraceBridge` | Perturbation of `tr((P H)²)` in the Frobenius norm |
| `Bridges.ZeroBridge` | Cross-validation loss zero: a joint tail bound for the average risk |

## FiniteCV

Finite-sample identities and bounds; needs only Lean's core library.

| module | content |
|---|---|
| `FiniteCV.ControlVariate` | Control variates under sampling designs without replacement |
| `FiniteCV.DualTarget` | Random and fixed targets, and limits of normalised errors |
| `FiniteCV.Impossibility` | Two models with the same observable variance scale |
| `FiniteCV.OneStepNet` | One training step: finite-sample algebra |
| `FiniteCV.OrderedAlgebra` | Exact ordered fields, finite sums and finite probability laws |
| `FiniteCV.PostSelection` | Selection after cross-validation |
| `FiniteCV.PriceTable` | The price table from second moments |
| `FiniteCV.TightConstants` | Feasible covariances, finite factor models and a tight bound for the inflation |
| `FiniteCV.TreeDichotomy` | A dichotomy for randomised trees |
| `FiniteCV.VarianceDecomposition` | Variance of fold means, and expectation of the naive variance estimate |

## CVBasics

Definitions of folds, learners and loss tables, and two-point experiments, used by `Stein`.

| module | content |
|---|---|
| `CVBasics.Defs.Asymptotic` | Asymptotics along triangular arrays |
| `CVBasics.Defs.CV` | Samples, folds, learners, loss tables and the variance decomposition |
| `CVBasics.Defs.CVTest` | Checks on the definitions, and `s² = D + C` |
| `CVBasics.Defs.FoldSeeds` | One seed per fold |
| `CVBasics.Defs.Linear` | Penalised linear classifiers |
| `CVBasics.Defs.Table` | Influence tables and estimators |
| `CVBasics.Defs.WithAux` | Randomness that the learner does not read |
| `CVBasics.Ext.TwoPoint` | Two-point experiments and estimators that see only the loss table |
| `CVBasics.Lib.Resample` | Re-drawing one coordinate under a product measure |
| `CVBasics.Models.MomentRule` | Classifiers given by moment rules |
| `CVBasics.Models.RidgeLogistic` | Ridge logistic regression without intercept |
