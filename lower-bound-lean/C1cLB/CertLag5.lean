module

public import C1cLB.FastOps
public import C1cLB.LagData5

@[expose] public section

namespace C1cLB

theorem lag_vca_45_ok : checkLagCellVcaFast cellUL_45 cellUR_45 cellG_45 = true := by decide +kernel
theorem lag_step_45_ok : pEq cellG_46 (pAdd cellG_45 (deltaContribH cellD_45)) = true := by decide +kernel
theorem lag_vca_46_ok : checkLagCellVcaFast cellUL_46 cellUR_46 cellG_46 = true := by decide +kernel
theorem lag_step_46_ok : pEq cellG_47 (pAdd cellG_46 (deltaContribH cellD_46)) = true := by decide +kernel
theorem lag_vca_47_ok : checkLagCellVcaFast cellUL_47 cellUR_47 cellG_47 = true := by decide +kernel
theorem lag_step_47_ok : pEq cellG_48 (pAdd cellG_47 (deltaContribH cellD_47)) = true := by decide +kernel
theorem lag_vca_48_ok : checkLagCellVcaFast cellUL_48 cellUR_48 cellG_48 = true := by decide +kernel
theorem lag_step_48_ok : pEq cellG_49 (pAdd cellG_48 (deltaContribH cellD_48)) = true := by decide +kernel
theorem lag_vca_49_ok : checkLagCellVcaFast cellUL_49 cellUR_49 cellG_49 = true := by decide +kernel
theorem lag_step_49_ok : pEq cellG_50 (pAdd cellG_49 (deltaContribH cellD_49)) = true := by decide +kernel

end C1cLB
