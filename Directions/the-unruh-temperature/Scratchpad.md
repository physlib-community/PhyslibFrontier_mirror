Done: QFT/RindlerFrame/Basic.lean proves right wedge coverage and inverse, null coordinate identities, the metric along arbitrary curves. QFT/RindlerFrame/Worldline.lean proves constant proper acceleration using future unit proper-time tangents. At ξ = 0 use worldline_zero and properAcceleration_zero.

Done: UnruhMode.lean continues the advanced wave using the lower half-plane prescription (not a Fourier characterization), including its proper-time phase at the origin. UnruhTransformation.lean normalizes the amplitudes, derives the squared ratio and applies the single-mode occupation theorem with κ = a. This models the mean, not the full two-wedge state.

Next: express inner_numberOperator_unruhTransformation in terms of natural and SI Unruh temperatures. Restore c by using acceleration divided by c as the frequency scale and check the exponent with energy ħω and thermal energy k_B T. Then check completion.

Done: both wedge subtraction lemmas name the partner amplitude weight and the right-wave docstring specifies the prefactor.
