module

public import AutocorrelationC1c.RegionCheckCore

@[expose] public section

namespace AutocorrelationC1c

theorem regionPhi_ok_0 : verifyRegionPhi 0 = true := by decide

theorem regionGLo_0_0 : verifyRegionGChunk 0 (dualRegions[0]!).aLoNum 0 = true := by decide
theorem regionGLo_0_1 : verifyRegionGChunk 0 (dualRegions[0]!).aLoNum 64 = true := by decide
theorem regionGLo_0_2 : verifyRegionGChunk 0 (dualRegions[0]!).aLoNum 128 = true := by decide
theorem regionGLo_0_3 : verifyRegionGChunk 0 (dualRegions[0]!).aLoNum 192 = true := by decide
theorem regionGLo_0_4 : verifyRegionGChunk 0 (dualRegions[0]!).aLoNum 256 = true := by decide
theorem regionGLo_0_5 : verifyRegionGChunk 0 (dualRegions[0]!).aLoNum 320 = true := by decide
theorem regionGLo_ok_0 : verifyRegionGAll 0 (dualRegions[0]!).aLoNum = true := by
  simp [verifyRegionGAll, regionGLo_0_0, regionGLo_0_1, regionGLo_0_2, regionGLo_0_3, regionGLo_0_4, regionGLo_0_5]

theorem regionGHi_0_0 : verifyRegionGChunk 0 (dualRegions[0]!).aHiNum 0 = true := by decide
theorem regionGHi_0_1 : verifyRegionGChunk 0 (dualRegions[0]!).aHiNum 64 = true := by decide
theorem regionGHi_0_2 : verifyRegionGChunk 0 (dualRegions[0]!).aHiNum 128 = true := by decide
theorem regionGHi_0_3 : verifyRegionGChunk 0 (dualRegions[0]!).aHiNum 192 = true := by decide
theorem regionGHi_0_4 : verifyRegionGChunk 0 (dualRegions[0]!).aHiNum 256 = true := by decide
theorem regionGHi_0_5 : verifyRegionGChunk 0 (dualRegions[0]!).aHiNum 320 = true := by decide
theorem regionGHi_ok_0 : verifyRegionGAll 0 (dualRegions[0]!).aHiNum = true := by
  simp [verifyRegionGAll, regionGHi_0_0, regionGHi_0_1, regionGHi_0_2, regionGHi_0_3, regionGHi_0_4, regionGHi_0_5]

end AutocorrelationC1c
