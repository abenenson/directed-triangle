module
public import DirectedTriangle.DensityScore

/-! # Full density score calibration -/

@[expose] public section
namespace DirectedTriangle.Density
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

theorem row158 : verify 158 = true := by decide +kernel
theorem row76 : verify 76 = true := by decide +kernel
theorem row254 : verify 254 = true := by decide +kernel
theorem row135 : verify 135 = true := by decide +kernel
theorem row201 : verify 201 = true := by decide +kernel
theorem row205 : verify 205 = true := by decide +kernel

end DirectedTriangle.Density
