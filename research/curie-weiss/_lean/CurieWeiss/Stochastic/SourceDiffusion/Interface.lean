module

public import CurieWeiss.Canonical.Interface
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.SourceDiffusion
noncomputable section
@[expose] public section

abbrev SourceInitial := Icc (-1:ℝ) 0

abbrev ContinuousPath := C(ℝ≥0,ℝ)

structure IsFilteredBrownian {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) : Prop where
  measurable : Measurable W
  adapted : ∀ t : ℝ≥0,Measurable[F t] (fun ω => W ω t)
  initial : ∀ᵐ ω : Ω ∂μ,W ω 0=0
  gaussianIncrement : ∀ s t : ℝ≥0,s≤t →
    μ.map (fun ω : Ω => W ω t-W ω s)=gaussianReal 0 (t-s)
  incrementIndependent : ∀ s t : ℝ≥0,s≤t →
    Indep (F s) (MeasurableSpace.comap (fun ω : Ω => W ω t-W ω s)
      (inferInstance : MeasurableSpace ℝ)) μ

def physicalProjection (x : ℝ) : ℝ := max (-1) (min 0 x)

def extendedDrift (p : Parameters) (x : ℝ) : ℝ :=
  CurieWeiss.exactDrift p.N (beta p) (physicalProjection x)

def extendedSigma (p : Parameters) (x : ℝ) : ℝ :=
  Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p) (physicalProjection x)/(p.N:ℝ))

def firstZeroHit (X : ContinuousPath) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t:ℝ≥0∞)) '' {t : ℝ≥0 | X t=0})

def boundedClock (τ : ℝ≥0∞) (T : ℝ≥0) : ℝ≥0 :=
  (min (T:ℝ≥0∞) τ).toNNReal

def unstoppedNoiseSum {Ω : Type*} (p : Parameters)
    (X W : Ω → ContinuousPath) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k : Fin (2^n),
    let s : ℝ≥0 := (k.val:ℝ≥0)*(T/(2:ℝ≥0)^n);
    let t : ℝ≥0 := s+T/(2:ℝ≥0)^n;
    extendedSigma p (X ω s)*(W ω t-W ω s)

def stoppedNoiseSum {Ω : Type*} (p : Parameters)
    (X W : Ω → ContinuousPath) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k : Fin (2^n),
    let s : ℝ≥0 := (k.val:ℝ≥0)*(T/(2:ℝ≥0)^n);
    let t : ℝ≥0 := s+T/(2:ℝ≥0)^n;
    if (s:ℝ≥0∞)<firstZeroHit (X ω)
    then extendedSigma p (X ω s)*(W ω t-W ω s) else 0

structure IsUnstoppedSourceSolution {Ω : Type*} [MeasurableSpace Ω]
    (p : Parameters) (v : SourceInitial) (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W X R I : Ω → ContinuousPath) : Prop where
  measurableX : Measurable X
  measurableR : Measurable R
  measurableI : Measurable I
  adaptedX : ∀ t : ℝ≥0,Measurable[F t] (fun ω => X ω t)
  adaptedR : ∀ t : ℝ≥0,Measurable[F t] (fun ω => R ω t)
  adaptedI : ∀ t : ℝ≥0,Measurable[F t] (fun ω => I ω t)
  initial : ∀ᵐ ω : Ω ∂μ,X ω 0=v.val
  regulatorInitial : ∀ᵐ ω : Ω ∂μ,R ω 0=0
  regulatorMonotone : ∀ᵐ ω : Ω ∂μ,Monotone (R ω)
  regulatorContact : ∀ᵐ ω : Ω ∂μ,∀ s t : ℝ≥0,s≤t →
    (∀ r∈Ioc s t,-1<X ω r) → R ω s=R ω t
  lowerBarrier : ∀ᵐ ω : Ω ∂μ,∀ t : ℝ≥0,-1≤X ω t
  integralLimit : ∀ T : ℝ≥0,
    Tendsto (fun n : ℕ => eLpNorm (fun ω : Ω =>
      unstoppedNoiseSum p X W T n ω-I ω T) 2 μ) Filter.atTop (𝓝 0)
  equation : ∀ᵐ ω : Ω ∂μ,∀ t : ℝ≥0,
    X ω t=v.val+(∫ r in (0:ℝ)..(t:ℝ),
      extendedDrift p (X ω (Real.toNNReal r)))+I ω t+R ω t

structure IsStoppedSourceSolution {Ω : Type*} [MeasurableSpace Ω]
    (p : Parameters) (v : SourceInitial) (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W X R I : Ω → ContinuousPath) : Prop where
  measurableX : Measurable X
  measurableR : Measurable R
  measurableI : Measurable I
  adaptedX : ∀ t : ℝ≥0,Measurable[F t] (fun ω => X ω t)
  adaptedR : ∀ t : ℝ≥0,Measurable[F t] (fun ω => R ω t)
  adaptedI : ∀ t : ℝ≥0,Measurable[F t] (fun ω => I ω t)
  initial : ∀ᵐ ω : Ω ∂μ,X ω 0=v.val
  regulatorInitial : ∀ᵐ ω : Ω ∂μ,R ω 0=0
  regulatorMonotone : ∀ᵐ ω : Ω ∂μ,Monotone (R ω)
  regulatorContact : ∀ᵐ ω : Ω ∂μ,∀ s t : ℝ≥0,s≤t →
    (∀ r∈Ioc s t,-1<X ω r) → R ω s=R ω t
  physical : ∀ᵐ ω : Ω ∂μ,∀ t : ℝ≥0,X ω t∈Icc (-1:ℝ) 0
  absorbed : ∀ᵐ ω : Ω ∂μ,∀ t : ℝ≥0,
    firstZeroHit (X ω)≤(t:ℝ≥0∞) → X ω t=0
  integralLimit : ∀ T : ℝ≥0,
    Tendsto (fun n : ℕ => eLpNorm (fun ω : Ω =>
      stoppedNoiseSum p X W T n ω-I ω T) 2 μ) Filter.atTop (𝓝 0)
  equation : ∀ᵐ ω : Ω ∂μ,∀ t : ℝ≥0,
    X ω t=v.val+(∫ r in (0:ℝ)..(boundedClock (firstZeroHit (X ω)) t:ℝ),
      extendedDrift p (X ω (Real.toNNReal r)))+I ω t+R ω t
end
end
end CurieWeiss.Stochastic.SourceDiffusion
