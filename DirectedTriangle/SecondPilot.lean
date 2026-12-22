module
public import DirectedTriangle.SecondScore

/-! # Full second score calibration -/

@[expose] public section
namespace DirectedTriangle.Second
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

theorem row158 : verify 158 = true := by decide +kernel
theorem row76 : verify 76 = true := by decide +kernel
theorem row107 : verify 107 = true := by decide +kernel
theorem row112 : verify 112 = true := by decide +kernel
theorem row283 : verify 283 = true := by decide +kernel
theorem row284 : verify 284 = true := by decide +kernel

end DirectedTriangle.Second
