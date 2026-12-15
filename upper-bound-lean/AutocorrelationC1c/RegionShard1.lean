module

public import AutocorrelationC1c.RegionCheckCore

@[expose] public section

namespace AutocorrelationC1c

theorem regionPhi_ok_1 : verifyRegionPhi 1 = true := by decide

theorem regionGLo_1_0 : verifyRegionGChunk 1 (dualRegions[1]!).aLoNum 0 = true := by decide
theorem regionGLo_1_1 : verifyRegionGChunk 1 (dualRegions[1]!).aLoNum 64 = true := by decide
theorem regionGLo_1_2 : verifyRegionGChunk 1 (dualRegions[1]!).aLoNum 128 = true := by decide
theorem regionGLo_1_3 : verifyRegionGChunk 1 (dualRegions[1]!).aLoNum 192 = true := by decide
theorem regionGLo_1_4 : verifyRegionGChunk 1 (dualRegions[1]!).aLoNum 256 = true := by decide
theorem regionGLo_1_5 : verifyRegionGChunk 1 (dualRegions[1]!).aLoNum 320 = true := by decide
theorem regionGLo_ok_1 : verifyRegionGAll 1 (dualRegions[1]!).aLoNum = true := by
  simp [verifyRegionGAll, regionGLo_1_0, regionGLo_1_1, regionGLo_1_2, regionGLo_1_3, regionGLo_1_4, regionGLo_1_5]

theorem regionGHi_1_0 : verifyRegionGChunk 1 (dualRegions[1]!).aHiNum 0 = true := by decide
theorem regionGHi_1_1 : verifyRegionGChunk 1 (dualRegions[1]!).aHiNum 64 = true := by decide
theorem regionGHi_1_2 : verifyRegionGChunk 1 (dualRegions[1]!).aHiNum 128 = true := by decide
theorem regionGHi_1_3 : verifyRegionGChunk 1 (dualRegions[1]!).aHiNum 192 = true := by decide
theorem regionGHi_1_4 : verifyRegionGChunk 1 (dualRegions[1]!).aHiNum 256 = true := by decide
theorem regionGHi_1_5 : verifyRegionGChunk 1 (dualRegions[1]!).aHiNum 320 = true := by decide
theorem regionGHi_ok_1 : verifyRegionGAll 1 (dualRegions[1]!).aHiNum = true := by
  simp [verifyRegionGAll, regionGHi_1_0, regionGHi_1_1, regionGHi_1_2, regionGHi_1_3, regionGHi_1_4, regionGHi_1_5]

end AutocorrelationC1c
