module

import CurieWeiss.Stochastic.CertifiedCloseout.Main
import CurieWeiss.Stochastic.CTMC.Certified.InitialGenerator
import CurieWeiss.Stochastic.CTMC.Certified.PathsCadlag

-- Genuine stochastic hitting times and their Green representations.
#check CurieWeiss.Stochastic.CTMC.jump_mean_equals_GJ
#check CurieWeiss.Stochastic.ActualMFPT.stopped_first_hit_mean
#check CurieWeiss.Stochastic.ActualMFPT.unstopped_first_hit_mean

-- Uniform comparison, the shared small-signal constant, and all three regimes.
#check CurieWeiss.Stochastic.ActualMFPT.stopped_uniform_comparison_and_small_signal
#check CurieWeiss.Stochastic.ActualMFPT.stopped_q25
#check CurieWeiss.Stochastic.ActualMFPT.unstopped_q25

-- Inspect the complete actual statement in the Lean output.
#print CurieWeiss.Stochastic.ActualMFPT.stopped_q25

#check CurieWeiss.Stochastic.CTMC.initial_generator
#check CurieWeiss.Stochastic.CTMC.paths_cadlag
