module

public import C1cLB.FastOps
public import C1cLB.LagData5

@[expose] public section

namespace C1cLB

theorem lag_vca_50_ok : checkLagCellVcaFast cellUL_50 cellUR_50 cellG_50 = true := by decide +kernel
theorem lag_step_50_ok : pEq cellG_51 (pAdd cellG_50 (deltaContribH cellD_50)) = true := by decide +kernel
theorem lag_vca_51_ok : checkLagCellVcaFast cellUL_51 cellUR_51 cellG_51 = true := by decide +kernel
theorem lag_step_51_ok : pEq cellG_52 (pAdd cellG_51 (deltaContribH cellD_51)) = true := by decide +kernel
theorem lag_vca_52_ok : checkLagCellVcaFast cellUL_52 cellUR_52 cellG_52 = true := by decide +kernel
theorem lag_step_52_ok : pEq cellG_53 (pAdd cellG_52 (deltaContribH cellD_52)) = true := by decide +kernel
theorem lag_vca_53_ok : checkLagCellVcaFast cellUL_53 cellUR_53 cellG_53 = true := by decide +kernel
theorem lag_step_53_ok : pEq cellG_54 (pAdd cellG_53 (deltaContribH cellD_53)) = true := by decide +kernel
theorem lag_vca_54_ok : checkLagCellVcaFast cellUL_54 cellUR_54 cellG_54 = true := by decide +kernel

end C1cLB
